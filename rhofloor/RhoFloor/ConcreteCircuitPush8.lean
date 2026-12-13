module

public import RhoFloor.Push8Cert
public import RhoFloor.ConcreteCircuitPush7

/-!
# Concrete 256-Bit Bitcoin `secp256k1` ECDLP Silicon Push #8 ("Rust-Mined Lean Push #2")

Unconditional depth and gate-count breakthroughs on exact 256-bit Bitcoin `secp256k1` ECDLP
(`SolvesSecpExact` / `SolvesSecpExactB2`), powered by the pure-kernel 5-variable certificates
and 800-point GF(2) dual orthogonality basis cached in `RhoFloor.Push8Cert`:

1. **Part 1 — Headline Depth Breakthroughs:**
   * `secp256k1_exact_u2_every_output_depth_ge_5` & `secp256k1_exact_u2_depth_ge_5`:
     Every single one of the 256 output bits of ANY unrestricted raw `Cslib` `U_2` circuit
     `SolvesSecpExact C` has depth **at least `5`** (`+1` full layer past Push #7's `4`)!
   * `secp256k1_exact_b2_noLinear_every_output_depth_ge_5` & `secp256k1_exact_b2_noLinear_depth_ge_5`:
     Same `5 ≤ C.outputDepths j` and `5 ≤ C.depth` for every zero-linear `B_2` circuit!
   * `secp256k1_exact_b2_andOutput_depth_ge_4`:
     Every AND/OR-root (nonlinear-root) output bit of ANY full 16-gate `B_2` circuit
     `SolvesSecpExactB2 C` has depth **at least `4`**!

2. **Part 2 — New Raw `U_2` & Zero-Linear `B_2` Size Records (`783` Binary / `784` Total):**
   * `secp256k1_exact_b2_sym_allAnd_size_ge_783`, `secp256k1_exact_b2_noLinear_size_ge_783`,
     `secp256k1_exact_u2_binaryGateCount_ge_783` (`+3` binary gates past Push #7's `780`!), and
     `secp256k1_exact_u2_size_ge_784` (`+3` total gates past Push #7's `781`!).

3. **Part 3 — New Full-`B_2` Size Records (`515` & `516`, `+3` Past Push #7's `513`!):**
   * `secp256k1_exact_b2_sym_size_ge_515`, `secp256k1_exact_b2_size_ge_515`,
     `secp256k1_exact_b2_sym_size_ge_516`, and `secp256k1_exact_b2_size_ge_516`!
-/

@[expose] public section

set_option maxRecDepth 65536
set_option exponentiation.threshold 1024

namespace RhoFloor.ConcreteCircuitPush8

open scoped BigOperators
open Cslib.Circuits
open RhoFloor.Secp256k1
open RhoFloor.CircuitDefs
open RhoFloor.GateElimFloor
open RhoFloor.GateElimSharp
open RhoFloor.AC0Floor
open RhoFloor.PTFSensitivityFloor
open RhoFloor.FullBasisGateElimFloor
open RhoFloor.ConcreteHardnessPush2
open RhoFloor.ConcreteCircuitPush3
open RhoFloor.ConcreteCircuitPush4
open RhoFloor.ConcreteCircuitPush5
open RhoFloor.ConcreteCircuitPush6
open RhoFloor.ConcreteCircuitDepthPush
open RhoFloor.ConcreteCircuitPush7
open RhoFloor.Push8Cert

/-! ## Part 0: Shared Exact-ECDLP & Push #8 5-Variable / Dual-800 Impossibility Primitives -/

private theorem exact_b2_eval_at_unique_p8 (C : B2Circuit 513 256) (hC : SolvesSecpExactB2 C)
    {k : ℕ} (hlo : 2 ^ 256 - Secp256k1.n ≤ k) (hhi : k < Secp256k1.n) (j : Fin 256) :
    C.eval (encodeSecpPoint ((k : ZMod Secp256k1.n) • Secp256k1.gen)) j = k.testBit j.val := by
  have hsol := hC (k : ZMod Secp256k1.n)
  unfold solvesSecpAtB2 at hsol
  set d := decodeNat (C.eval (encodeSecpPoint ((k : ZMod Secp256k1.n) • Secp256k1.gen)))
  have hd_lt : d < 2 ^ 256 := decodeNat_lt_p6 _
  have hmod : d % Secp256k1.n = k := by
    have hv := congrArg ZMod.val hsol
    rw [ZMod.val_natCast, ZMod.val_natCast_of_lt hhi] at hv
    exact hv
  have hn_big : 2 ^ 256 < Secp256k1.n * 2 := by decide
  have hd_eq : d = k := by
    have hdiv := Nat.div_add_mod d Secp256k1.n
    rw [hmod] at hdiv
    have hq : d / Secp256k1.n < 2 := Nat.div_lt_of_lt_mul (lt_trans hd_lt hn_big)
    interval_cases (d / Secp256k1.n) <;> omega
  have hbits : C.eval (encodeSecpPoint ((k : ZMod Secp256k1.n) • Secp256k1.gen)) = encodeNat 256 k := by
    have he := encodeNat_decodeNat_p6 (C.eval (encodeSecpPoint ((k : ZMod Secp256k1.n) • Secp256k1.gen)))
    change encodeNat 256 d = _ at he
    rw [hd_eq] at he
    exact he.symm
  rw [hbits]; rfl

private theorem zmod_ne_zero_of_unique_range_p8 {k : ℕ}
    (hlo : 2 ^ 256 - Secp256k1.n ≤ k) (hhi : k < Secp256k1.n) :
    (k : ZMod Secp256k1.n) ≠ 0 := by
  intro h0
  have hv := congrArg ZMod.val h0
  rw [ZMod.val_natCast_of_lt hhi, ZMod.val_zero] at hv
  have hpos : 0 < 2 ^ 256 - Secp256k1.n := by decide
  omega

private theorem bool_eq_of_ne_not_p8 {a b : Bool} (h : a ≠ !b) : a = b := by
  cases a <;> cases b <;> first | rfl | exact absurd rfl h

private theorem bool_not_eq_of_ne_p8 {a b : Bool} (h : a ≠ b) : (!a) = b := by
  cases a <;> cases b <;> first | rfl | exact absurd rfl h

private theorem pad_fin512_p8 (m : ℕ) (hm : m ≤ 512) :
    ∀ (S : Finset (Fin 512)), S.card ≤ m → ∃ T : Finset (Fin 512), S ⊆ T ∧ T.card = m := by
  intro S hle
  suffices ∀ d (S : Finset (Fin 512)), S.card + d = m → ∃ T : Finset (Fin 512), S ⊆ T ∧ T.card = m by
    exact this (m - S.card) S (by omega)
  intro d
  induction d with
  | zero => intro S h; exact ⟨S, Finset.Subset.refl _, by omega⟩
  | succ d ih =>
      intro S h
      have hlt : S.card < (Finset.univ : Finset (Fin 512)).card := by
        rw [Finset.card_univ, Fintype.card_fin]; omega
      obtain ⟨x, _, hx⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
      have hcard : (insert x S).card + d = m := by rw [Finset.card_insert_of_notMem hx]; omega
      obtain ⟨T, hsub, hT⟩ := ih (insert x S) hcard
      exact ⟨T, Finset.Subset.trans (Finset.subset_insert x S) hsub, hT⟩

private theorem finset4_cannot_force_output_p8
    (Cmat : B2Circuit 513 256) (hCmat : SolvesSecpExactB2 Cmat)
    (j : Fin 256) (S : Finset (Fin 512)) (hS : S.card ≤ 4) (f : Fin 512 → Bool) (target : Bool)
    (hforce : ∀ x : ZMod Secp256k1.n, x ≠ 0 →
      (∀ a ∈ S, encodeSecpPoint (x • Secp256k1.gen) ⟨a.val + 1, by omega⟩ = f a) →
      Cmat.eval (encodeSecpPoint (x • Secp256k1.gen)) j = target) :
    False := by
  obtain ⟨T, hST, hT4⟩ := pad_fin512_p8 4 (by decide) S hS
  obtain ⟨a, haT⟩ := Finset.card_pos.mp (by omega : 0 < T.card)
  let T1 := T.erase a
  have hT1 : T1.card = 3 := by rw [Finset.card_erase_of_mem haT, hT4]
  obtain ⟨b, hb1⟩ := Finset.card_pos.mp (by omega : 0 < T1.card)
  let T2 := T1.erase b
  have hT2 : T2.card = 2 := by rw [Finset.card_erase_of_mem hb1, hT1]
  obtain ⟨c, hc2⟩ := Finset.card_pos.mp (by omega : 0 < T2.card)
  let T3 := T2.erase c
  have hT3 : T3.card = 1 := by rw [Finset.card_erase_of_mem hc2, hT2]
  obtain ⟨d, hd3⟩ := Finset.card_pos.mp (by omega : 0 < T3.card)
  have hab : a ≠ b := (Finset.mem_erase.mp hb1).1.symm
  have hac : a ≠ c := (Finset.mem_erase.mp (Finset.mem_erase.mp hc2).2).1.symm
  have had : a ≠ d := (Finset.mem_erase.mp (Finset.mem_erase.mp (Finset.mem_erase.mp hd3).2).2).1.symm
  have hbc : b ≠ c := (Finset.mem_erase.mp hc2).1.symm
  have hbd : b ≠ d := (Finset.mem_erase.mp (Finset.mem_erase.mp hd3).2).1.symm
  have hcd : c ≠ d := (Finset.mem_erase.mp hd3).1.symm
  have hTeq : T = {a, b, c, d} := by
    have hsub : ({a, b, c, d} : Finset (Fin 512)) ⊆ T := by
      intro u hu
      simp only [Finset.mem_insert, Finset.mem_singleton] at hu
      rcases hu with rfl | rfl | rfl | rfl
      · exact haT
      · exact (Finset.mem_erase.mp hb1).2
      · exact (Finset.mem_erase.mp (Finset.mem_erase.mp hc2).2).2
      · exact (Finset.mem_erase.mp (Finset.mem_erase.mp (Finset.mem_erase.mp hd3).2).2).2
    have hc4 : ({a, b, c, d} : Finset (Fin 512)).card = 4 := by
      rw [Finset.card_insert_of_notMem (by simp [hab, hac, had]),
          Finset.card_insert_of_notMem (by simp [hbc, hbd]),
          Finset.card_pair hcd]
    exact (Finset.eq_of_subset_of_card_le hsub (by omega)).symm
  obtain ⟨k, hlo, hhi, hkj, hxa, hxb, hxc, hxd⟩ :=
    secp256k1_exact_all32_output_quad_coord j a b c d hab hac had hbc hbd hcd (!target) (f a) (f b) (f c) (f d)
  have hne0 := zmod_ne_zero_of_unique_range_p8 hlo hhi
  have hf := hforce (k : ZMod Secp256k1.n) hne0 fun u hu => by
    have huT : u ∈ ({a, b, c, d} : Finset (Fin 512)) := hTeq ▸ hST hu
    simp only [Finset.mem_insert, Finset.mem_singleton] at huT
    rcases huT with rfl | rfl | rfl | rfl
    · exact hxa
    · exact hxb
    · exact hxc
    · exact hxd
  rw [exact_b2_eval_at_unique_p8 Cmat hCmat hlo hhi j, hkj] at hf
  cases target <;> cases hf

private theorem finset4_513_cannot_force_output_p8
    (Cmat : B2Circuit 513 256) (hCmat : SolvesSecpExactB2 Cmat)
    (j : Fin 256) (S : Finset (Fin 513)) (hpos : ∀ a ∈ S, 1 ≤ a.val) (hS : S.card ≤ 4)
    (f : Fin 513 → Bool) (target : Bool)
    (hforce : ∀ x : ZMod Secp256k1.n, x ≠ 0 →
      (∀ a ∈ S, encodeSecpPoint (x • Secp256k1.gen) a = f a) →
      Cmat.eval (encodeSecpPoint (x • Secp256k1.gen)) j = target) :
    False := by
  let S' : Finset (Fin 512) := S.image fun a => ⟨a.val - 1, by omega⟩
  have hS' : S'.card ≤ 4 := le_trans Finset.card_image_le hS
  apply finset4_cannot_force_output_p8 Cmat hCmat j S' hS' (fun a => f ⟨a.val + 1, by omega⟩) target
  intro x hx hmatch
  apply hforce x hx
  intro a ha
  have ha1 := hpos a ha
  let a' : Fin 512 := ⟨a.val - 1, by omega⟩
  have ha'_mem : a' ∈ S' := Finset.mem_image_of_mem _ ha
  have hm := hmatch a' ha'_mem
  have heq : (⟨a'.val + 1, by omega⟩ : Fin 513) = a := Fin.ext (by dsimp [a']; omega)
  rwa [heq] at hm

private theorem pair_out_finset3_cannot_force_output_p8
    (Cmat : B2Circuit 513 256) (hCmat : SolvesSecpExactB2 Cmat)
    (j₁ j₂ : Fin 256) (h12 : j₁ ≠ j₂)
    (S : Finset (Fin 513)) (hpos : ∀ a ∈ S, 1 ≤ a.val) (hS : S.card ≤ 3)
    (f : Fin 513 → Bool) (s₂ target : Bool)
    (hforce : ∀ x : ZMod Secp256k1.n, x ≠ 0 →
      Cmat.eval (encodeSecpPoint (x • Secp256k1.gen)) j₂ = s₂ →
      (∀ a ∈ S, encodeSecpPoint (x • Secp256k1.gen) a = f a) →
      Cmat.eval (encodeSecpPoint (x • Secp256k1.gen)) j₁ = target) :
    False := by
  let S' : Finset (Fin 512) := S.image fun a => ⟨a.val - 1, by omega⟩
  have hS' : S'.card ≤ 3 := le_trans Finset.card_image_le hS
  obtain ⟨T, hST, hT3⟩ := pad_fin512_p8 3 (by decide) S' hS'
  obtain ⟨a, haT⟩ := Finset.card_pos.mp (by omega : 0 < T.card)
  let T1 := T.erase a
  have hT1 : T1.card = 2 := by rw [Finset.card_erase_of_mem haT, hT3]
  obtain ⟨b, hb1⟩ := Finset.card_pos.mp (by omega : 0 < T1.card)
  let T2 := T1.erase b
  have hT2 : T2.card = 1 := by rw [Finset.card_erase_of_mem hb1, hT1]
  obtain ⟨c, hc2⟩ := Finset.card_pos.mp (by omega : 0 < T2.card)
  have hab : a ≠ b := (Finset.mem_erase.mp hb1).1.symm
  have hac : a ≠ c := (Finset.mem_erase.mp (Finset.mem_erase.mp hc2).2).1.symm
  have hbc : b ≠ c := (Finset.mem_erase.mp hc2).1.symm
  have hTeq : T = {a, b, c} := by
    have hsub : ({a, b, c} : Finset (Fin 512)) ⊆ T := by
      intro u hu
      simp only [Finset.mem_insert, Finset.mem_singleton] at hu
      rcases hu with rfl | rfl | rfl
      · exact haT
      · exact (Finset.mem_erase.mp hb1).2
      · exact (Finset.mem_erase.mp (Finset.mem_erase.mp hc2).2).2
    have hc3 : ({a, b, c} : Finset (Fin 512)).card = 3 := by
      rw [Finset.card_insert_of_notMem (by simp [hab, hac]), Finset.card_pair hbc]
    exact (Finset.eq_of_subset_of_card_le hsub (by omega)).symm
  let f' : Fin 512 → Bool := fun u => f ⟨u.val + 1, by omega⟩
  obtain ⟨k, hlo, hhi, hk1, hk2, hxa, hxb, hxc⟩ :=
    secp256k1_exact_all32_pair_output_triple_coord j₁ j₂ h12 a b c hab hac hbc (!target) s₂ (f' a) (f' b) (f' c)
  have hne0 := zmod_ne_zero_of_unique_range_p8 hlo hhi
  have hf := hforce (k : ZMod Secp256k1.n) hne0
    (by rw [exact_b2_eval_at_unique_p8 Cmat hCmat hlo hhi j₂, hk2]) fun u hu => by
      have hu1 := hpos u hu
      let u' : Fin 512 := ⟨u.val - 1, by omega⟩
      have huT : u' ∈ ({a, b, c} : Finset (Fin 512)) := hTeq ▸ hST (Finset.mem_image_of_mem _ hu)
      simp only [Finset.mem_insert, Finset.mem_singleton] at huT
      rcases huT with h | h | h
      · have heq : (⟨a.val + 1, by omega⟩ : Fin 513) = u :=
          Fin.ext (show a.val + 1 = u.val by have := congrArg Fin.val h; dsimp [u'] at this; omega)
        rw [← heq]; exact hxa
      · have heq : (⟨b.val + 1, by omega⟩ : Fin 513) = u :=
          Fin.ext (show b.val + 1 = u.val by have := congrArg Fin.val h; dsimp [u'] at this; omega)
        rw [← heq]; exact hxb
      · have heq : (⟨c.val + 1, by omega⟩ : Fin 513) = u :=
          Fin.ext (show c.val + 1 = u.val by have := congrArg Fin.val h; dsimp [u'] at this; omega)
        rw [← heq]; exact hxc
  rw [exact_b2_eval_at_unique_p8 Cmat hCmat hlo hhi j₁, hk1] at hf
  cases target <;> cases hf

/-- **No Nonempty XOR of Output Bits Is Affine Over `GF(2)` (`secp256k1_exact_b2_no_nonempty_xor_affine`):**
Immediate pure-kernel consequence of the 800-point dual orthogonality basis
`secp256k1_exact_dual800_orthogonality`! -/
theorem secp256k1_exact_b2_no_nonempty_xor_affine (Cmat : B2Circuit 513 256)
    (hCmat : SolvesSecpExactB2 Cmat) (J : Finset (Fin 256)) (hJ : J.Nonempty)
    (c : ZMod 2) (w : Fin 513 → ZMod 2) :
    ¬ (∀ x : ZMod Secp256k1.n, x ≠ 0 →
      (∑ j ∈ J, b2z (Cmat.eval (encodeSecpPoint (x • Secp256k1.gen)) j)) =
        c + ∑ i : Fin 513, w i * b2z (encodeSecpPoint (x • Secp256k1.gen) i)) := by
  intro haff
  obtain ⟨j₀, hj₀⟩ := hJ
  obtain ⟨ks, W, hrange, hsum0, hcoord0, hdelta⟩ := secp256k1_exact_dual800_orthogonality
  have h1 : ∀ t : Fin 800,
      W j₀ t * (∑ j ∈ J, b2z (Cmat.eval (encodeSecpPoint ((ks t : ZMod Secp256k1.n) • Secp256k1.gen)) j)) =
      W j₀ t * (c + ∑ i : Fin 513, w i * b2z (encodeSecpPoint ((ks t : ZMod Secp256k1.n) • Secp256k1.gen) i)) := by
    intro t
    have hne0 := zmod_ne_zero_of_unique_range_p8 (hrange t).1 (hrange t).2
    rw [haff (ks t : ZMod Secp256k1.n) hne0]
  have hsum_eq : (∑ t : Fin 800, W j₀ t * (∑ j ∈ J, b2z (Cmat.eval (encodeSecpPoint ((ks t : ZMod Secp256k1.n) • Secp256k1.gen)) j))) =
      (∑ t : Fin 800, W j₀ t * (c + ∑ i : Fin 513, w i * b2z (encodeSecpPoint ((ks t : ZMod Secp256k1.n) • Secp256k1.gen) i))) :=
    Finset.sum_congr rfl fun t _ => h1 t
  have hb2z : ∀ b : Bool, b2z b = if b then (1 : ZMod 2) else 0 := fun b => by cases b <;> rfl
  have hlhs : (∑ t : Fin 800, W j₀ t * (∑ j ∈ J, b2z (Cmat.eval (encodeSecpPoint ((ks t : ZMod Secp256k1.n) • Secp256k1.gen)) j))) = 1 := by
    have hstep : ∀ t : Fin 800,
        W j₀ t * (∑ j ∈ J, b2z (Cmat.eval (encodeSecpPoint ((ks t : ZMod Secp256k1.n) • Secp256k1.gen)) j)) =
        ∑ j ∈ J, W j₀ t * (if (ks t).testBit j.val then (1 : ZMod 2) else 0) := by
      intro t
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [exact_b2_eval_at_unique_p8 Cmat hCmat (hrange t).1 (hrange t).2 j, hb2z]
    rw [Finset.sum_congr rfl fun t _ => hstep t, Finset.sum_comm]
    have hinner : ∀ j ∈ J, (∑ t : Fin 800, W j₀ t * (if (ks t).testBit j.val then (1 : ZMod 2) else 0)) =
        if j = j₀ then (1 : ZMod 2) else 0 := fun j _ => hdelta j₀ j
    rw [Finset.sum_congr rfl hinner, Finset.sum_ite_eq' J j₀]
    simp [hj₀]
  have hrhs : (∑ t : Fin 800, W j₀ t * (c + ∑ i : Fin 513, w i * b2z (encodeSecpPoint ((ks t : ZMod Secp256k1.n) • Secp256k1.gen) i))) = 0 := by
    simp only [mul_add, Finset.sum_add_distrib]
    have hc0 : (∑ t : Fin 800, W j₀ t * c) = 0 := by
      rw [← Finset.sum_mul, hsum0 j₀, zero_mul]
    have hcoord_all : (∑ t : Fin 800, W j₀ t * ∑ i : Fin 513, w i * b2z (encodeSecpPoint ((ks t : ZMod Secp256k1.n) • Secp256k1.gen) i)) = 0 := by
      have hre : ∀ t : Fin 800,
          W j₀ t * ∑ i : Fin 513, w i * b2z (encodeSecpPoint ((ks t : ZMod Secp256k1.n) • Secp256k1.gen) i) =
          ∑ i : Fin 513, w i * (W j₀ t * b2z (encodeSecpPoint ((ks t : ZMod Secp256k1.n) • Secp256k1.gen) i)) := by
        intro t; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => by ring
      rw [Finset.sum_congr rfl fun t _ => hre t, Finset.sum_comm]
      apply Finset.sum_eq_zero; intro i _
      rw [← Finset.mul_sum]
      by_cases hi0 : i.val = 0
      · have hi_eq : i = ⟨0, by decide⟩ := Fin.ext hi0
        subst hi_eq
        have hbit0 : ∀ t : Fin 800, b2z (encodeSecpPoint ((ks t : ZMod Secp256k1.n) • Secp256k1.gen) ⟨0, by decide⟩) = 1 := fun t => by
          rw [b2_encodeSecpPoint_bit0_true_of_ne_zero (zmod_ne_zero_of_unique_range_p8 (hrange t).1 (hrange t).2)]; rfl
        have hsum_t : (∑ t : Fin 800, W j₀ t * b2z (encodeSecpPoint ((ks t : ZMod Secp256k1.n) • Secp256k1.gen) ⟨0, by decide⟩)) = 0 := by
          simp only [hbit0, mul_one]; exact hsum0 j₀
        rw [hsum_t, mul_zero]
      · let a : Fin 512 := ⟨i.val - 1, by omega⟩
        have ha_eq : (⟨a.val + 1, by omega⟩ : Fin 513) = i := Fin.ext (by dsimp [a]; omega)
        rw [← ha_eq]
        have hsum_t : (∑ t : Fin 800, W j₀ t * b2z (encodeSecpPoint ((ks t : ZMod Secp256k1.n) • Secp256k1.gen) ⟨a.val + 1, by omega⟩)) = 0 := by
          simpa only [hb2z] using hcoord0 j₀ a
        rw [hsum_t, mul_zero]
    rw [hc0, hcoord_all, zero_add]
  rw [hlhs, hrhs] at hsum_eq
  exact one_ne_zero hsum_eq

/-- **No Pair XOR of Output Bits Is Affine Over `GF(2)` (`secp256k1_exact_b2_no_pair_xor_affine`):** -/
theorem secp256k1_exact_b2_no_pair_xor_affine (Cmat : B2Circuit 513 256)
    (hCmat : SolvesSecpExactB2 Cmat) (j₁ j₂ : Fin 256) (h12 : j₁ ≠ j₂)
    (c : ZMod 2) (w : Fin 513 → ZMod 2) :
    ¬ (∀ x : ZMod Secp256k1.n, x ≠ 0 →
      b2z (xor (Cmat.eval (encodeSecpPoint (x • Secp256k1.gen)) j₁)
               (Cmat.eval (encodeSecpPoint (x • Secp256k1.gen)) j₂)) =
        c + ∑ i : Fin 513, w i * b2z (encodeSecpPoint (x • Secp256k1.gen) i)) := by
  intro haff
  apply secp256k1_exact_b2_no_nonempty_xor_affine Cmat hCmat {j₁, j₂} (by simp) c w
  intro x hx
  rw [Finset.sum_pair h12]
  have hbx : ∀ p q : Bool, b2z p + b2z q = b2z (xor p q) := fun p q => by cases p <;> cases q <;> decide
  rw [hbx]
  exact haff x hx

/-! ## Part 1: Unconditional Depth Breakthroughs (`5 ≤ depth` in `U_2`, `4 ≤ depth` on AND/OR-Root `B_2`) -/

private def wireDepsP8 {g : ℕ} (P : B2Program 513 g) : B2Wire 513 g → Finset (Fin 512)
  | .input a => if h : 1 ≤ a.val then {⟨a.val - 1, by omega⟩} else ∅
  | .gate u =>
      match g, P, u with
      | _ + 1, .gate prev line, u =>
          Fin.lastCases
            (wireDepsP8 prev line.left ∪ wireDepsP8 prev line.right)
            (fun u' => wireDepsP8 prev (.gate u'))
            u

private theorem wireDepsP8_castSucc {g : ℕ} (P : B2Program 513 g) (line : B2Gate 513 g)
    (w : B2Wire 513 g) :
    wireDepsP8 (P.gate line) w.castSucc = wireDepsP8 P w := by
  cases w with
  | input a => simp [B2Wire.castSucc, wireDepsP8]
  | gate u => simp [B2Wire.castSucc, wireDepsP8]

private theorem wireDepsP8_gate_last {g : ℕ} (P : B2Program 513 g) (line : B2Gate 513 g) :
    wireDepsP8 (P.gate line) (.gate (Fin.last g)) = wireDepsP8 P line.left ∪ wireDepsP8 P line.right := by
  simp [wireDepsP8]

private theorem wireDepsP8_card_le :
    ∀ {g : ℕ} (P : B2Program 513 g) (w : B2Wire 513 g),
      (wireDepsP8 P w).card ≤ 2 ^ (P.wireDepths w)
  | 0, .empty, .input a => by
      simp only [wireDepsP8, B2Program.wireDepths, pow_zero]
      split_ifs <;> simp
  | 0, .empty, .gate u => Fin.elim0 u
  | g + 1, .gate prev line, .input a => by
      simp only [wireDepsP8, B2Program.wireDepths, pow_zero]
      split_ifs <;> simp
  | g + 1, .gate prev line, .gate u => by
      cases u using Fin.lastCases with
      | last =>
          rw [wireDepsP8_gate_last, B2Program.wireDepths, B2Program.depths_gate_last]
          have hL := wireDepsP8_card_le prev line.left
          have hR := wireDepsP8_card_le prev line.right
          have h1 : 2 ^ prev.wireDepths line.left ≤ 2 ^ max (prev.wireDepths line.left) (prev.wireDepths line.right) :=
            Nat.pow_le_pow_right (by decide) (le_max_left _ _)
          have h2 : 2 ^ prev.wireDepths line.right ≤ 2 ^ max (prev.wireDepths line.left) (prev.wireDepths line.right) :=
            Nat.pow_le_pow_right (by decide) (le_max_right _ _)
          have hcu := Finset.card_union_le (wireDepsP8 prev line.left) (wireDepsP8 prev line.right)
          rw [Nat.pow_succ]; omega
      | cast u' =>
          have h := wireDepsP8_card_le prev (.gate u')
          simpa [wireDepsP8, B2Program.wireDepths, B2Program.depths_gate_castSucc] using h

private theorem wireDepsP8_eval_eq :
    ∀ {g : ℕ} (P : B2Program 513 g) (w : B2Wire 513 g) (xb yb : Fin 513 → Bool),
      xb ⟨0, by decide⟩ = true → yb ⟨0, by decide⟩ = true →
      (∀ a ∈ wireDepsP8 P w, xb ⟨a.val + 1, by omega⟩ = yb ⟨a.val + 1, by omega⟩) →
      P.trace xb w = P.trace yb w
  | _, P, .input a, xb, yb, hx0, hy0, hmatch => by
      simp only [B2Program.trace_input]
      by_cases ha : 1 ≤ a.val
      · let a' : Fin 512 := ⟨a.val - 1, by omega⟩
        have hmem : a' ∈ wireDepsP8 P (.input a) := by simp [wireDepsP8, ha, a']
        have hm := hmatch a' hmem
        have heq : (⟨a'.val + 1, by omega⟩ : Fin 513) = a := Fin.ext (by dsimp [a']; omega)
        rwa [heq] at hm
      · have ha0 : a = ⟨0, by decide⟩ := Fin.ext (show a.val = 0 by omega)
        rw [ha0, hx0, hy0]
  | 0, .empty, .gate u, _, _, _, _, _ => Fin.elim0 u
  | g + 1, .gate prev line, .gate u, xb, yb, hx0, hy0, hmatch => by
      cases u using Fin.lastCases with
      | last =>
          rw [wireDepsP8_gate_last] at hmatch
          rw [B2Program.trace_gate, B2Program.trace_gate, B2Program.eval_gate_last, B2Program.eval_gate_last]
          have hL := wireDepsP8_eval_eq prev line.left xb yb hx0 hy0
            (fun a ha => hmatch a (Finset.mem_union_left _ ha))
          have hR := wireDepsP8_eval_eq prev line.right xb yb hx0 hy0
            (fun a ha => hmatch a (Finset.mem_union_right _ ha))
          rw [hL, hR]
      | cast u' =>
          have hmatch' : ∀ a ∈ wireDepsP8 prev (.gate u'), xb ⟨a.val + 1, by omega⟩ = yb ⟨a.val + 1, by omega⟩ := by
            simpa [wireDepsP8] using hmatch
          have h := wireDepsP8_eval_eq prev (.gate u') xb yb hx0 hy0 hmatch'
          simpa [B2Program.trace_gate, B2Program.eval_gate_castSucc] using h

/-- **UNCONDITIONAL FULL-`B_2` AND/OR-ROOT DEPTH BREAKTHROUGH (`4 ≤ C.outputDepths j`):**
In ANY full 16-gate `B_2` circuit `C : B2Circuit 513 256` solving Bitcoin's exact 256-bit
`secp256k1` ECDLP, EVERY output bit whose root gate `u` is nonlinear (AND/OR/NAND/NOR-type,
`isAndTypeB2Op (C.program.lines u).op = true`) has depth **at least `4`**! -/
theorem secp256k1_exact_b2_andOutput_depth_ge_4 (C : B2Circuit 513 256)
    (hC : SolvesSecpExactB2 C) (j : Fin 256) (u : Fin C.size)
    (hout : C.outputs j = .gate u) (hand : isAndTypeB2Op (C.program.lines u).op = true) :
    4 ≤ C.outputDepths j := by
  by_contra hlt
  have hle3 : C.outputDepths j ≤ 3 := by omega
  unfold B2Circuit.outputDepths at hle3
  rw [hout, B2Program.wireDepths, C.program.depths_eq_lines u] at hle3
  have hdL : C.program.wireDepths (C.program.lines u).left ≤ 2 := by omega
  have hdR : C.program.wireDepths (C.program.lines u).right ≤ 2 := by omega
  have hSL : (wireDepsP8 C.program (C.program.lines u).left).card ≤ 4 :=
    le_trans (wireDepsP8_card_le C.program (C.program.lines u).left)
      (le_trans (Nat.pow_le_pow_right (by decide) hdL) (by decide))
  have hSR : (wireDepsP8 C.program (C.program.lines u).right).card ≤ 4 :=
    le_trans (wireDepsP8_card_le C.program (C.program.lines u).right)
      (le_trans (Nat.pow_le_pow_right (by decide) hdR) (by decide))
  obtain ⟨cL, _, maj, hmin⟩ := andType_unique_minority_p6 hand
  by_cases hex : ∃ x₀ : ZMod Secp256k1.n, x₀ ≠ 0 ∧
      C.program.trace (encodeSecpPoint (x₀ • Secp256k1.gen)) (C.program.lines u).left = cL
  · obtain ⟨x₀, hx₀, hL0⟩ := hex
    apply finset4_cannot_force_output_p8 C hC j (wireDepsP8 C.program (C.program.lines u).left) hSL
      (fun a => encodeSecpPoint (x₀ • Secp256k1.gen) ⟨a.val + 1, by omega⟩) maj
    intro x hx hmatch
    have hLx : C.program.trace (encodeSecpPoint (x • Secp256k1.gen)) (C.program.lines u).left = cL := by
      rw [← hL0]
      exact wireDepsP8_eval_eq C.program (C.program.lines u).left _ _
        (b2_encodeSecpPoint_bit0_true_of_ne_zero hx) (b2_encodeSecpPoint_bit0_true_of_ne_zero hx₀) hmatch
    unfold B2Circuit.eval
    rw [hout, B2Program.trace_gate, C.program.eval_eq_lines, hLx, andType_ctrl_left_p6 hmin]
  · push Not at hex
    let x₀ : ZMod Secp256k1.n := 1
    have hx₀ : x₀ ≠ 0 := one_ne_zero
    apply finset4_cannot_force_output_p8 C hC j (wireDepsP8 C.program (C.program.lines u).right) hSR
      (fun a => encodeSecpPoint (x₀ • Secp256k1.gen) ⟨a.val + 1, by omega⟩)
      (C.eval (encodeSecpPoint (x₀ • Secp256k1.gen)) j)
    intro x hx hmatch
    have hLx : C.program.trace (encodeSecpPoint (x • Secp256k1.gen)) (C.program.lines u).left = !cL :=
      (bool_not_eq_of_ne_p8 (Ne.symm (hex x hx))).symm
    have hL0 : C.program.trace (encodeSecpPoint (x₀ • Secp256k1.gen)) (C.program.lines u).left = !cL :=
      (bool_not_eq_of_ne_p8 (Ne.symm (hex x₀ hx₀))).symm
    have hRx : C.program.trace (encodeSecpPoint (x • Secp256k1.gen)) (C.program.lines u).right =
        C.program.trace (encodeSecpPoint (x₀ • Secp256k1.gen)) (C.program.lines u).right :=
      wireDepsP8_eval_eq C.program (C.program.lines u).right _ _
        (b2_encodeSecpPoint_bit0_true_of_ne_zero hx) (b2_encodeSecpPoint_bit0_true_of_ne_zero hx₀) hmatch
    unfold B2Circuit.eval
    rw [hout, B2Program.trace_gate, B2Program.trace_gate, C.program.eval_eq_lines, C.program.eval_eq_lines,
      hLx, hL0, hRx]

/-! ### 1b. Shared Exact-ECDLP Simplification & `IsKDNF` Depth-5 Theorem for Zero-Linear `B_2` & Raw `U_2` -/

private theorem materializeOutputsAux_nonlinearGateCount_eq_p8 {n k : ℕ} (hn : 0 < n) (P : B2Program n k) :
    ∀ (m : ℕ) (outs : Fin m → B2SymWire n k),
      (materializeOutputsAux hn P m outs).program.nonlinearGateCount = P.nonlinearGateCount
  | 0, _ => rfl
  | m + 1, outs => by
      rw [materializeOutputsAux]
      set prev := materializeOutputsAux hn P m (fun j => outs j.castSucc)
      have ih : prev.program.nonlinearGateCount = P.nonlinearGateCount :=
        materializeOutputsAux_nonlinearGateCount_eq_p8 hn P m (fun j => outs j.castSucc)
      dsimp only
      split
      · exact ih
      · dsimp only
        rw [B2Program.nonlinearGateCount_gate]
        have hnot_and : isAndTypeB2Op (fun a _ => !a) = false := by decide
        rw [hnot_and]; simp only [Bool.false_eq_true, ↓reduceIte, add_zero]; exact ih
      · rename_i b _
        dsimp only
        rw [B2Program.nonlinearGateCount_gate]
        have hconst_and : isAndTypeB2Op (fun _ _ => b) = false := by cases b <;> decide
        rw [hconst_and]; simp only [Bool.false_eq_true, ↓reduceIte, add_zero]; exact ih

private def inMapTrue0P8 : Fin 513 → B2SymWire 513 0 :=
  fun i => if i.val = 0 then .const true else .wire false (.input i)

private def symEnvP8 {n g k : ℕ} (env : B2Wire n g → B2SymWire n k) :
    B2SymWire n g → B2SymWire n k
  | .const b => .const b
  | .wire neg w =>
      match env w with
      | .const b => .const (xor neg b)
      | .wire neg' w' => .wire (xor neg neg') w'

private theorem symEnvP8_eval {n g k : ℕ} (P : B2Program n g) (Q : B2Program n k)
    (env : B2Wire n g → B2SymWire n k) (xb : Fin n → Bool)
    (henv : ∀ w, (env w).eval Q xb = P.trace xb w) (s : B2SymWire n g) :
    (symEnvP8 env s).eval Q xb = s.eval P xb := by
  cases s with
  | const b => rfl
  | wire neg w =>
      dsimp only [symEnvP8, B2SymWire.eval]
      have hw := henv w
      cases h : env w with
      | const b => rw [h] at hw; dsimp only [B2SymWire.eval] at hw ⊢; rw [← hw]
      | wire neg' w' =>
          rw [h] at hw; dsimp only [B2SymWire.eval] at hw ⊢
          rw [← hw]; cases neg <;> cases neg' <;> cases Q.trace xb w' <;> rfl

private def b2SymWireDepthP8 {n k : ℕ} (P : B2Program n k) : B2SymWire n k → ℕ
  | .const _ => 0
  | .wire _ w => P.wireDepths w

private theorem b2SymWireDepthP8_castSucc {n k : ℕ} (P : B2Program n k) (line : B2Gate n k)
    (s : B2SymWire n k) :
    b2SymWireDepthP8 (P.gate line) s.castSucc = b2SymWireDepthP8 P s := by
  cases s <;> simp [B2SymWire.castSucc, b2SymWireDepthP8]

private theorem b2SymUnary_depthP8_le {n k : ℕ} (P : B2Program n k) (f : Bool → Bool) (w : B2Wire n k) :
    b2SymWireDepthP8 P (b2SymUnary f w) ≤ P.wireDepths w := by
  unfold b2SymUnary; split_ifs <;> simp [b2SymWireDepthP8]

private theorem b2SymUnary_no_input0_p8 {k : ℕ} (f : Bool → Bool) (w : B2Wire 513 k)
    (hw : ∀ a : Fin 513, w = .input a → 1 ≤ a.val) :
    ∀ neg a, b2SymUnary f w = .wire neg (.input a) → 1 ≤ a.val := by
  unfold b2SymUnary
  cases f false <;> cases f true <;> intro neg a heq <;> simp at heq
  · exact hw a heq.2
  · exact hw a heq.2

private theorem b2SimplifyProgramOv_no_input0_aux_p8 :
    ∀ {g : ℕ} (gateOv : Fin g → Option Bool) (P : B2Program 513 g),
      (∀ w neg a, (b2SimplifyProgramOv inMapTrue0P8 gateOv P).env w = .wire neg (.input a) → 1 ≤ a.val) ∧
      (∀ u : Fin (b2SimplifyProgramOv inMapTrue0P8 gateOv P).size,
        (∀ a, ((b2SimplifyProgramOv inMapTrue0P8 gateOv P).program.lines u).left = .input a → 1 ≤ a.val) ∧
        (∀ a, ((b2SimplifyProgramOv inMapTrue0P8 gateOv P).program.lines u).right = .input a → 1 ≤ a.val))
  | 0, _, .empty => by
      refine ⟨fun w neg a h => ?_, fun u => Fin.elim0 u⟩
      cases w with
      | gate u => exact Fin.elim0 u
      | input i =>
          simp only [b2SimplifyProgramOv, inMapTrue0P8] at h
          by_cases hi : i.val = 0
          · simp [hi] at h
          · simp only [hi, ↓reduceIte, B2SymWire.wire.injEq, B2Wire.input.injEq] at h; omega
  | g + 1, gateOv, .gate prev line => by
      obtain ⟨ih_env, ih_lines⟩ := b2SimplifyProgramOv_no_input0_aux_p8 (fun v => gateOv v.castSucc) prev
      rw [b2SimplifyProgramOv]
      set prevS := b2SimplifyProgramOv inMapTrue0P8 (fun v => gateOv v.castSucc) prev
      cases hOv : gateOv (Fin.last g) with
      | some b =>
          dsimp only
          refine ⟨fun w neg a hw => ?_, ih_lines⟩
          cases w with
          | input i => exact ih_env (.input i) neg a hw
          | gate u =>
              cases u using Fin.lastCases with
              | last => simp [b2WireLastCases] at hw
              | cast u' => exact ih_env (.gate u') neg a (by simpa [b2WireLastCases] using hw)
      | none =>
          dsimp only
          cases hsim : b2SimplifyGate prevS.env line with
          | elim val =>
              dsimp only
              have hval : ∀ neg a, val = .wire neg (.input a) → 1 ≤ a.val := by
                unfold b2SimplifyGate at hsim
                cases hl : prevS.env line.left with
                | const c₁ =>
                    cases hr : prevS.env line.right with
                    | const c₂ => simp [hl, hr] at hsim; subst hsim; intro _ _ h; cases h
                    | wire neg₂ w₂ =>
                        simp [hl, hr] at hsim; subst hsim
                        exact b2SymUnary_no_input0_p8 _ w₂ (fun a ha => ih_env line.right neg₂ a (by rw [hr, ha]))
                | wire neg₁ w₁ =>
                    cases hr : prevS.env line.right with
                    | const c₂ =>
                        simp [hl, hr] at hsim; subst hsim
                        exact b2SymUnary_no_input0_p8 _ w₁ (fun a ha => ih_env line.left neg₁ a (by rw [hl, ha]))
                    | wire neg₂ w₂ =>
                        simp only [hl, hr] at hsim
                        split_ifs at hsim
                        · injection hsim with hval; subst hval
                          exact b2SymUnary_no_input0_p8 _ w₁ (fun a ha => ih_env line.left neg₁ a (by rw [hl, ha]))
                        · injection hsim with hval; subst hval
                          exact b2SymUnary_no_input0_p8 _ w₁ (fun a ha => ih_env line.left neg₁ a (by rw [hl, ha]))
                        · injection hsim with hval; subst hval
                          exact b2SymUnary_no_input0_p8 _ w₂ (fun a ha => ih_env line.right neg₂ a (by rw [hr, ha]))
              refine ⟨fun w neg a hw => ?_, ih_lines⟩
              cases w with
              | input i => exact ih_env (.input i) neg a (by simpa [b2WireLastCases] using hw)
              | gate u =>
                  cases u using Fin.lastCases with
                  | last => exact hval neg a (by simpa [b2WireLastCases] using hw)
                  | cast u' => exact ih_env (.gate u') neg a (by simpa [b2WireLastCases] using hw)
          | keep line' =>
              dsimp only
              have hline' : (∀ a, line'.left = .input a → 1 ≤ a.val) ∧
                  (∀ a, line'.right = .input a → 1 ≤ a.val) := by
                have hspec := b2SimplifyGate_keep_spec prevS.env line line' hsim
                rcases hspec.2.2.2.2 with ⟨neg₁, neg₂, hl, hr, _⟩
                exact ⟨fun a ha => ih_env line.left neg₁ a (by rw [hl, ha]),
                       fun a ha => ih_env line.right neg₂ a (by rw [hr, ha])⟩
              refine ⟨fun w neg a hw => ?_, fun u => ?_⟩
              · cases w with
                | input i =>
                    simp only [b2WireLastCases_input] at hw
                    cases h1 : prevS.env (.input i) with
                    | const _ => rw [h1] at hw; cases hw
                    | wire n1 w1 =>
                        rw [h1] at hw; cases w1 with
                        | input a' =>
                            simp only [B2SymWire.castSucc, B2Wire.castSucc, B2SymWire.wire.injEq,
                              B2Wire.input.injEq] at hw
                            exact ih_env (.input i) n1 a (by rw [h1, hw.2])
                        | gate _ => simp [B2SymWire.castSucc, B2Wire.castSucc] at hw
                | gate u =>
                    cases u using Fin.lastCases with
                    | last => simp [b2WireLastCases] at hw
                    | cast u' =>
                        simp only [b2WireLastCases_gate_castSucc] at hw
                        cases h1 : prevS.env (.gate u') with
                        | const _ => rw [h1] at hw; cases hw
                        | wire n1 w1 =>
                            rw [h1] at hw; cases w1 with
                            | input a' =>
                                simp only [B2SymWire.castSucc, B2Wire.castSucc, B2SymWire.wire.injEq,
                                  B2Wire.input.injEq] at hw
                                exact ih_env (.gate u') n1 a (by rw [h1, hw.2])
                            | gate _ => simp [B2SymWire.castSucc, B2Wire.castSucc] at hw
              · cases u using Fin.lastCases with
                | last =>
                    simp only [B2Program.lines_gate_last, B2Gate.mapWires]
                    constructor
                    · intro a ha; cases hl : line'.left with
                      | input a' => rw [hl] at ha; simp only [B2Wire.castSucc, B2Wire.input.injEq] at ha; exact hline'.1 a (by rw [hl, ha])
                      | gate _ => rw [hl] at ha; cases ha
                    · intro a ha; cases hr : line'.right with
                      | input a' => rw [hr] at ha; simp only [B2Wire.castSucc, B2Wire.input.injEq] at ha; exact hline'.2 a (by rw [hr, ha])
                      | gate _ => rw [hr] at ha; cases ha
                | cast u' =>
                    simp only [B2Program.lines_gate_castSucc, B2Gate.mapWires]
                    constructor
                    · intro a ha; cases hl : (prevS.program.lines u').left with
                      | input a' => rw [hl] at ha; simp only [B2Wire.castSucc, B2Wire.input.injEq] at ha; exact (ih_lines u').1 a (by rw [hl, ha])
                      | gate _ => rw [hl] at ha; cases ha
                    · intro a ha; cases hr : (prevS.program.lines u').right with
                      | input a' => rw [hr] at ha; simp only [B2Wire.castSucc, B2Wire.input.injEq] at ha; exact (ih_lines u').2 a (by rw [hr, ha])
                      | gate _ => rw [hr] at ha; cases ha

private theorem b2SimplifyProgramOv_wireDepths_le_p8 {n n' : ℕ} (inMap : Fin n → B2SymWire n' 0) :
    ∀ {g : ℕ} (gateOv : Fin g → Option Bool) (P : B2Program n g) (w : B2Wire n g),
      b2SymWireDepthP8 (b2SimplifyProgramOv inMap gateOv P).program
        ((b2SimplifyProgramOv inMap gateOv P).env w) ≤ P.wireDepths w
  | 0, _, .empty, .input i => by
      simp only [b2SimplifyProgramOv, B2Program.wireDepths]
      cases inMap i with
      | const _ => simp [b2SymWireDepthP8]
      | wire _ w' =>
          cases w' with
          | input _ => simp [b2SymWireDepthP8, B2Program.wireDepths]
          | gate u => exact Fin.elim0 u
  | 0, _, .empty, .gate u => Fin.elim0 u
  | g + 1, gateOv, .gate prev line, w => by
      have ih := b2SimplifyProgramOv_wireDepths_le_p8 inMap (fun v => gateOv v.castSucc) prev
      rw [b2SimplifyProgramOv]
      set prevS := b2SimplifyProgramOv inMap (fun v => gateOv v.castSucc) prev
      cases hOv : gateOv (Fin.last g) with
      | some b =>
          cases w with
          | input i => exact ih (.input i)
          | gate u =>
              cases u using Fin.lastCases with
              | last => simp [b2SymWireDepthP8]
              | cast u' =>
                  simp only [b2WireLastCases_gate_castSucc, B2Program.wireDepths,
                    B2Program.depths_gate_castSucc]
                  exact ih (.gate u')
      | none =>
          cases hsg : b2SimplifyGate prevS.env line with
          | elim val =>
              cases w with
              | input i => exact ih (.input i)
              | gate u =>
                  cases u using Fin.lastCases with
                  | last =>
                      simp only [b2WireLastCases_gate_last, B2Program.wireDepths, B2Program.depths_gate_last]
                      have hval_le : b2SymWireDepthP8 prevS.program val ≤
                          max (b2SymWireDepthP8 prevS.program (prevS.env line.left))
                              (b2SymWireDepthP8 prevS.program (prevS.env line.right)) := by
                        unfold b2SimplifyGate at hsg
                        cases h1 : prevS.env line.left with
                        | const _ =>
                            cases h2 : prevS.env line.right with
                            | const _ =>
                                simp only [h1, h2, B2SimplifyGateResult.elim.injEq] at hsg
                                subst hsg; simp [b2SymWireDepthP8]
                            | wire _ w₂ =>
                                simp only [h1, h2, B2SimplifyGateResult.elim.injEq] at hsg
                                subst hsg
                                exact le_trans (b2SymUnary_depthP8_le prevS.program _ w₂) (le_max_right _ _)
                        | wire _ w₁ =>
                            cases h2 : prevS.env line.right with
                            | const _ =>
                                simp only [h1, h2, B2SimplifyGateResult.elim.injEq] at hsg
                                subst hsg
                                exact le_trans (b2SymUnary_depthP8_le prevS.program _ w₁) (le_max_left _ _)
                            | wire _ w₂ =>
                                simp only [h1, h2] at hsg
                                split_ifs at hsg
                                · injection hsg with hv; subst hv
                                  exact le_trans (b2SymUnary_depthP8_le prevS.program _ w₁) (le_max_left _ _)
                                · injection hsg with hv; subst hv
                                  exact le_trans (b2SymUnary_depthP8_le prevS.program _ w₁) (le_max_left _ _)
                                · injection hsg with hv; subst hv
                                  exact le_trans (b2SymUnary_depthP8_le prevS.program _ w₂) (le_max_right _ _)
                      have hl := ih line.left; have hr := ih line.right
                      simp only [B2Program.wireDepths] at hl hr
                      omega
                  | cast u' =>
                      simp only [b2WireLastCases_gate_castSucc, B2Program.wireDepths,
                        B2Program.depths_gate_castSucc]
                      exact ih (.gate u')
          | keep line' =>
              have hspec := b2SimplifyGate_keep_spec prevS.env line line' hsg
              cases w with
              | input i =>
                  simp only [b2WireLastCases_input, b2SymWireDepthP8_castSucc]
                  exact ih (.input i)
              | gate u =>
                  cases u using Fin.lastCases with
                  | last =>
                      rcases hspec.2.2.2.2 with ⟨neg₁, neg₂, hl, hr, _⟩
                      simp only [b2WireLastCases_gate_last, b2SymWireDepthP8, B2Program.wireDepths,
                        B2Program.depths_gate_last]
                      have h1 := ih line.left; rw [hl] at h1; dsimp only [b2SymWireDepthP8] at h1
                      have h2 := ih line.right; rw [hr] at h2; dsimp only [b2SymWireDepthP8] at h2
                      simp only [B2Program.wireDepths] at h1 h2
                      omega
                  | cast u' =>
                      simp only [b2WireLastCases_gate_castSucc, b2SymWireDepthP8_castSucc,
                        B2Program.wireDepths, B2Program.depths_gate_castSucc]
                      exact ih (.gate u')

private theorem boolProgramToB2Acc_wireDepths_le_p8 {n : ℕ} :
    ∀ {g : ℕ} (P : Program Boolean.signature n g) (w : Wire n g),
      b2SymWireDepthP8 (boolProgramToB2Acc P).program ((boolProgramToB2Acc P).env w) ≤ P.wireDepths w
  | 0, .empty, .input _ => by simp [boolProgramToB2Acc, b2SymWireDepthP8, B2Program.wireDepths]
  | 0, .empty, .gate u => Fin.elim0 u
  | g + 1, .gate prev ⟨op, wires⟩, w => by
      have ih := boolProgramToB2Acc_wireDepths_le_p8 prev
      have hwc : ∀ {k : ℕ} (a : B2SymWire n k) (f : Wire n g → B2SymWire n k) (w' : Wire n g),
          Wire.lastCases (motive := fun _ => B2SymWire n k) a f w'.castSucc = f w' := fun a f w' => by
        cases w' <;> simp [Wire.lastCases]
      have hwl : ∀ {k : ℕ} (a : B2SymWire n k) (f : Wire n g → B2SymWire n k),
          Wire.lastCases (motive := fun _ => B2SymWire n k) a f (.gate (Fin.last g)) = a := fun _ _ => by
        simp [Wire.lastCases]
      have hline_le : ∀ idx : Fin (Boolean.signature.Arity op),
          prev.wireDepths (wires idx) + 1 ≤ (prev.gate ⟨op, wires⟩).wireDepths (.gate (Fin.last g)) := by
        intro idx
        rw [Program.wireDepths_gateWire, Program.depths_gate_last]
        have hpos : 0 < Line.depth ⟨op, wires⟩ prev.wireDepths := Line.depth_pos ⟨op, wires⟩ prev.wireDepths
        have hall := (Line.depth_le_add_one_iff ⟨op, wires⟩ prev.wireDepths
          (d := Line.depth ⟨op, wires⟩ prev.wireDepths - 1)).mp (by omega)
        have hle := hall idx
        dsimp only at hle
        omega
      cases op with
      | const b =>
          rw [boolProgramToB2Acc]; dsimp only
          refine Wire.lastCases ?_ (fun w' => ?_) w
          · rw [hwl]; simp [b2SymWireDepthP8]
          · rw [hwc, Program.wireDepths_gate_castSucc]; exact ih w'
      | not =>
          rw [boolProgramToB2Acc]; dsimp only
          refine Wire.lastCases ?_ (fun w' => ?_) w
          · rw [hwl]
            have h0 := ih (wires 0); have hstep := hline_le 0
            cases h : (boolProgramToB2Acc prev).env (wires 0) with
            | const _ => simp [b2SymWireDepthP8]
            | wire _ w₀ => rw [h] at h0; dsimp only [b2SymWireDepthP8] at h0 ⊢; omega
          · rw [hwc, Program.wireDepths_gate_castSucc]; exact ih w'
      | and =>
          rw [boolProgramToB2Acc]
          have h0 := ih (wires 0); have h1 := ih (wires 1)
          have hs0 := hline_le 0; have hs1 := hline_le 1
          cases e0 : (boolProgramToB2Acc prev).env (wires 0) with
          | const _ =>
              cases e1 : (boolProgramToB2Acc prev).env (wires 1) with
              | const _ =>
                  dsimp only; refine Wire.lastCases ?_ (fun w' => ?_) w
                  · rw [hwl]; simp [b2SymWireDepthP8]
                  · rw [hwc, Program.wireDepths_gate_castSucc]; exact ih w'
              | wire _ w₂ =>
                  dsimp only; refine Wire.lastCases ?_ (fun w' => ?_) w
                  · rw [hwl]; rw [e1] at h1; dsimp only [b2SymWireDepthP8] at h1
                    exact le_trans (b2SymUnary_depthP8_le (boolProgramToB2Acc prev).program _ w₂) (by omega)
                  · rw [hwc, Program.wireDepths_gate_castSucc]; exact ih w'
          | wire _ w₁ =>
              cases e1 : (boolProgramToB2Acc prev).env (wires 1) with
              | const _ =>
                  dsimp only; refine Wire.lastCases ?_ (fun w' => ?_) w
                  · rw [hwl]; rw [e0] at h0; dsimp only [b2SymWireDepthP8] at h0
                    exact le_trans (b2SymUnary_depthP8_le (boolProgramToB2Acc prev).program _ w₁) (by omega)
                  · rw [hwc, Program.wireDepths_gate_castSucc]; exact ih w'
              | wire _ w₂ =>
                  dsimp only; refine Wire.lastCases ?_ (fun w' => ?_) w
                  · rw [hwl]; rw [e0] at h0; rw [e1] at h1
                    dsimp only [b2SymWireDepthP8] at h0 h1 ⊢
                    simp only [B2Program.wireDepths, B2Program.depths_gate_last] at h0 h1 ⊢; omega
                  · rw [hwc, b2SymWireDepthP8_castSucc, Program.wireDepths_gate_castSucc]; exact ih w'
      | or =>
          rw [boolProgramToB2Acc]
          have h0 := ih (wires 0); have h1 := ih (wires 1)
          have hs0 := hline_le 0; have hs1 := hline_le 1
          cases e0 : (boolProgramToB2Acc prev).env (wires 0) with
          | const _ =>
              cases e1 : (boolProgramToB2Acc prev).env (wires 1) with
              | const _ =>
                  dsimp only; refine Wire.lastCases ?_ (fun w' => ?_) w
                  · rw [hwl]; simp [b2SymWireDepthP8]
                  · rw [hwc, Program.wireDepths_gate_castSucc]; exact ih w'
              | wire _ w₂ =>
                  dsimp only; refine Wire.lastCases ?_ (fun w' => ?_) w
                  · rw [hwl]; rw [e1] at h1; dsimp only [b2SymWireDepthP8] at h1
                    exact le_trans (b2SymUnary_depthP8_le (boolProgramToB2Acc prev).program _ w₂) (by omega)
                  · rw [hwc, Program.wireDepths_gate_castSucc]; exact ih w'
          | wire _ w₁ =>
              cases e1 : (boolProgramToB2Acc prev).env (wires 1) with
              | const _ =>
                  dsimp only; refine Wire.lastCases ?_ (fun w' => ?_) w
                  · rw [hwl]; rw [e0] at h0; dsimp only [b2SymWireDepthP8] at h0
                    exact le_trans (b2SymUnary_depthP8_le (boolProgramToB2Acc prev).program _ w₁) (by omega)
                  · rw [hwc, Program.wireDepths_gate_castSucc]; exact ih w'
              | wire _ w₂ =>
                  dsimp only; refine Wire.lastCases ?_ (fun w' => ?_) w
                  · rw [hwl]; rw [e0] at h0; rw [e1] at h1
                    dsimp only [b2SymWireDepthP8] at h0 h1 ⊢
                    simp only [B2Program.wireDepths, B2Program.depths_gate_last] at h0 h1 ⊢; omega
                  · rw [hwc, b2SymWireDepthP8_castSucc, Program.wireDepths_gate_castSucc]; exact ih w'

private theorem b2_sym_simplify_p8 {g : ℕ} (P : B2Program 513 g)
    (outs : Fin 256 → B2SymWire 513 g) (hP : SolvesSecpExactB2Sym P outs) :
    ∃ (Cmat : B2Circuit 513 256) (_ : SolvesSecpExactB2 Cmat)
      (s e : ℕ) (Q : B2Program 513 s) (neg : Fin 256 → Bool) (gOut : Fin 256 → Fin s),
      s + e = g ∧
      (Finset.univ.image gOut).card = 256 ∧
      256 ≤ Q.nonlinearGateCount + e ∧
      (∀ u : Fin s, (Q.lines u).left ≠ (Q.lines u).right ∧ isEssentialB2Op (Q.lines u).op = true) ∧
      (∀ u : Fin s,
        (∀ a, (Q.lines u).left = .input a → 1 ≤ a.val) ∧
        (∀ a, (Q.lines u).right = .input a → 1 ≤ a.val)) ∧
      (∀ (x : ZMod Secp256k1.n), x ≠ 0 → ∀ j : Fin 256,
        Q.trace (encodeSecpPoint (x • Secp256k1.gen)) (.gate (gOut j)) =
          xor (neg j) (Cmat.eval (encodeSecpPoint (x • Secp256k1.gen)) j)) ∧
      (∀ j : Fin 256, Q.depths (gOut j) ≤ b2SymWireDepthP8 P (outs j)) ∧
      ((∀ u : Fin g, isAndTypeB2Op (P.lines u).op = true) →
        ∀ u : Fin s, isAndTypeB2Op (Q.lines u).op = true) := by
  classical
  let M := materializeOutputsAux (by decide : 0 < 513) P 256 outs
  let Cmat : B2Circuit 513 256 := ⟨M.size, M.program, M.outputs⟩
  have hCmat_eval : ∀ xb j, Cmat.eval xb j = (outs j).eval P xb := fun xb j => M.output_eval xb j
  have hCmat : SolvesSecpExactB2 Cmat := by
    intro x; unfold solvesSecpAtB2
    have hfun : Cmat.eval (encodeSecpPoint (x • Secp256k1.gen)) =
        fun j => (outs j).eval P (encodeSecpPoint (x • Secp256k1.gen)) :=
      funext fun j => hCmat_eval _ j
    rw [hfun]; exact hP x
  have hP_nl : 256 ≤ P.nonlinearGateCount := by
    have h := secp256k1_exact_b2_nonlinear_ge_256 Cmat hCmat
    unfold B2Circuit.nonlinearGateCount at h; dsimp only [Cmat] at h
    rw [materializeOutputsAux_nonlinearGateCount_eq_p8 (by decide : 0 < 513) P 256 outs] at h
    exact h
  let SN := b2SimplifyProgram inMapTrue0P8 P
  let e : ℕ := SN.eliminated.card
  have hsz_eq : SN.size + e = g :=
    b2SimplifyProgramOv_size_add_eliminated inMapTrue0P8 (fun _ => none) P
  have hnl_SN : 256 ≤ SN.program.nonlinearGateCount + e := by
    have h1 := b2SimplifyProgramOv_nonlinear_add_eliminated inMapTrue0P8 (fun _ => none) P
    have h2 : (P.nonlinearGates ∩ SN.eliminated).card ≤ e := Finset.card_le_card Finset.inter_subset_right
    change SN.program.nonlinearGateCount + (P.nonlinearGates ∩ SN.eliminated).card = P.nonlinearGateCount at h1
    omega
  have hnorm := b2SimplifyProgramOv_normalized inMapTrue0P8 (fun _ => none) P
  have hno0 := b2SimplifyProgramOv_no_input0_aux_p8 (fun _ => none) P
  have hsound_x : ∀ (x : ZMod Secp256k1.n), x ≠ 0 → ∀ j : Fin 256,
      (symEnvP8 SN.env (outs j)).eval SN.program (encodeSecpPoint (x • Secp256k1.gen)) =
        Cmat.eval (encodeSecpPoint (x • Secp256k1.gen)) j := by
    intro x hx j
    rw [hCmat_eval _ j]
    refine symEnvP8_eval P SN.program SN.env (encodeSecpPoint (x • Secp256k1.gen)) (fun w => ?_) (outs j)
    have h := b2SimplifyProgramOv_sound inMapTrue0P8 (fun _ => none) P
      (encodeSecpPoint (x • Secp256k1.gen)) (fun _ _ h => by cases h) w
    have hxb0 := b2_encodeSecpPoint_bit0_true_of_ne_zero hx
    have hmap : (fun i => (inMapTrue0P8 i).eval .empty (encodeSecpPoint (x • Secp256k1.gen))) =
        encodeSecpPoint (x • Secp256k1.gen) := by
      funext i; unfold inMapTrue0P8
      by_cases hi : i.val = 0
      · have hi' : i = ⟨0, by decide⟩ := Fin.ext hi
        subst hi'; simpa [B2SymWire.eval] using hxb0.symm
      · simp [hi, B2SymWire.eval, B2Program.trace]
    rw [hmap] at h; exact h
  have hout_gate : ∀ j : Fin 256, ∃ (neg : Bool) (u : Fin SN.size),
      symEnvP8 SN.env (outs j) = .wire neg (.gate u) := by
    intro j
    cases h : symEnvP8 SN.env (outs j) with
    | const c =>
        exfalso
        apply secp256k1_exact_b2_no_affine_output Cmat hCmat j (b2z c) (fun _ => 0)
        intro x hx
        have hs := hsound_x x hx j
        rw [h, B2SymWire.eval] at hs; rw [← hs]; simp
    | wire neg w =>
        cases w with
        | gate u => exact ⟨neg, u, rfl⟩
        | input a =>
            exfalso
            apply secp256k1_exact_b2_no_affine_output Cmat hCmat j (b2z neg) (fun i => if i = a then 1 else 0)
            intro x hx
            have hs := hsound_x x hx j
            rw [h, B2SymWire.eval, B2Program.trace_input] at hs; rw [← hs]
            have hbx : b2z (xor neg (encodeSecpPoint (x • Secp256k1.gen) a)) =
                b2z neg + b2z (encodeSecpPoint (x • Secp256k1.gen) a) := by
              cases neg <;> cases encodeSecpPoint (x • Secp256k1.gen) a <;> decide
            rw [hbx]; simp
  choose neg gOut hgOut using hout_gate
  have htrace_out : ∀ (x : ZMod Secp256k1.n), x ≠ 0 → ∀ j : Fin 256,
      SN.program.trace (encodeSecpPoint (x • Secp256k1.gen)) (.gate (gOut j)) =
        xor (neg j) (Cmat.eval (encodeSecpPoint (x • Secp256k1.gen)) j) := by
    intro x hx j
    have h := hsound_x x hx j
    rw [hgOut j, B2SymWire.eval] at h
    exact (bool_xor_eq_iff (neg j) _ _).mp h
  have hginj : Function.Injective gOut := by
    intro j₁ j₂ heq
    by_contra hne
    have hJ : ({j₁, j₂} : Finset (Fin 256)).card ≤ 10 :=
      le_trans (Finset.card_le_two (a := j₁) (b := j₂)) (by decide)
    obtain ⟨k, hlo, hhi, hk⟩ := secp256k1_exact_all_k_outputs {j₁, j₂} hJ
      (fun j => if j = j₁ then false else !(xor (neg j₁) (neg j₂)))
    have h1 : k.testBit j₁.val = false := by simpa using hk j₁ (by simp)
    have h2 : k.testBit j₂.val = !(xor (neg j₁) (neg j₂)) := by simpa [Ne.symm hne] using hk j₂ (by simp)
    have hne0 := zmod_ne_zero_of_unique_range_p8 hlo hhi
    have ht1 := htrace_out (k : ZMod Secp256k1.n) hne0 j₁
    have ht2 := htrace_out (k : ZMod Secp256k1.n) hne0 j₂
    rw [heq] at ht1
    have h3 := ht1.symm.trans ht2
    rw [exact_b2_eval_at_unique_p8 Cmat hCmat hlo hhi j₁,
        exact_b2_eval_at_unique_p8 Cmat hCmat hlo hhi j₂, h1, h2] at h3
    cases hn1 : neg j₁ <;> cases hn2 : neg j₂ <;> simp [hn1, hn2] at h3
  have hO_card : (Finset.univ.image gOut).card = 256 := by
    rw [Finset.card_image_of_injective _ hginj, Finset.card_univ, Fintype.card_fin]
  have hdep : ∀ j : Fin 256, SN.program.depths (gOut j) ≤ b2SymWireDepthP8 P (outs j) := by
    intro j
    have h1 : b2SymWireDepthP8 SN.program (symEnvP8 SN.env (outs j)) ≤ b2SymWireDepthP8 P (outs j) := by
      cases ho : outs j with
      | const _ => simp [symEnvP8, b2SymWireDepthP8]
      | wire b w =>
          have hle : b2SymWireDepthP8 SN.program (SN.env w) ≤ P.wireDepths w :=
            b2SimplifyProgramOv_wireDepths_le_p8 inMapTrue0P8 (fun _ => none) P w
          dsimp only [symEnvP8, b2SymWireDepthP8]
          cases he : SN.env w with
          | const _ => simp
          | wire _ w' => rw [he] at hle; exact hle
    rw [hgOut j] at h1; exact h1
  refine ⟨Cmat, hCmat, SN.size, e, SN.program, neg, gOut, hsz_eq, hO_card, hnl_SN, hnorm, hno0.2,
    htrace_out, hdep, fun hall => b2SimplifyProgramOv_allAndType inMapTrue0P8 (fun _ => none) P hall⟩

private def IsKDNFP8 {s : ℕ} (P : B2Program 513 s) (w : B2Wire 513 s) (b : Bool) (k : ℕ) : Prop :=
  ∀ xb : Fin 513 → Bool, xb ⟨0, by decide⟩ = true → P.trace xb w = b →
    ∃ S : Finset (Fin 512), S.card ≤ k ∧
      ∀ yb : Fin 513 → Bool, yb ⟨0, by decide⟩ = true →
        (∀ a ∈ S, yb ⟨a.val + 1, by omega⟩ = xb ⟨a.val + 1, by omega⟩) →
        P.trace yb w = b

private def TwoKillers1P8 {s : ℕ} (P : B2Program 513 s) (w : B2Wire 513 s) (b : Bool) : Prop :=
  ∃ (a₁ a₂ : Fin 512), a₁ ≠ a₂ ∧ ∃ (c₁ c₂ : Bool),
    (∀ xb : Fin 513 → Bool, xb ⟨0, by decide⟩ = true →
      xb ⟨a₁.val + 1, by omega⟩ = c₁ → P.trace xb w = b) ∧
    (∀ xb : Fin 513 → Bool, xb ⟨0, by decide⟩ = true →
      xb ⟨a₂.val + 1, by omega⟩ = c₂ → P.trace xb w = b)

private theorem isKDNFP8_of_deps {s : ℕ} (P : B2Program 513 s) (w : B2Wire 513 s) (b : Bool)
    {k : ℕ} (hk : (wireDepsP8 P w).card ≤ k) :
    IsKDNFP8 P w b k := by
  intro xb hx0 htr
  refine ⟨wireDepsP8 P w, hk, fun yb hy0 hm => ?_⟩
  rw [← htr]
  exact wireDepsP8_eval_eq P w yb xb hy0 hx0 hm

private theorem isKDNFP8_and_gate_maj {s : ℕ} (P : B2Program 513 s) (v : Fin s)
    {cL cR maj : Bool}
    (hmin : ∀ a b : Bool, (P.lines v).op a b = !maj ↔ (a = !cL ∧ b = !cR))
    {k : ℕ}
    (hL : IsKDNFP8 P (P.lines v).left cL k) (hR : IsKDNFP8 P (P.lines v).right cR k) :
    IsKDNFP8 P (.gate v) maj k := by
  intro xb hx0 htr
  rw [B2Program.trace_gate, P.eval_eq_lines] at htr
  by_cases h1 : P.trace xb (P.lines v).left = cL
  · obtain ⟨S, hS, hforce⟩ := hL xb hx0 h1
    refine ⟨S, hS, fun yb hy0 hm => ?_⟩
    rw [B2Program.trace_gate, P.eval_eq_lines, hforce yb hy0 hm, andType_ctrl_left_p6 hmin]
  · have h2 : P.trace xb (P.lines v).right = cR := by
      by_contra h2'
      have h1' : P.trace xb (P.lines v).left = !cL := (bool_not_eq_of_ne_p8 (Ne.symm h1)).symm
      have h2'' : P.trace xb (P.lines v).right = !cR := (bool_not_eq_of_ne_p8 (Ne.symm h2')).symm
      have hnm := (hmin _ _).mpr ⟨h1', h2''⟩
      rw [htr] at hnm; cases maj <;> cases hnm
    obtain ⟨S, hS, hforce⟩ := hR xb hx0 h2
    refine ⟨S, hS, fun yb hy0 hm => ?_⟩
    rw [B2Program.trace_gate, P.eval_eq_lines, hforce yb hy0 hm, andType_ctrl_right_p6 hmin]

private theorem isKDNFP8_and_gate_min {s : ℕ} (P : B2Program 513 s) (v : Fin s)
    {cL cR maj : Bool}
    (hmin : ∀ a b : Bool, (P.lines v).op a b = !maj ↔ (a = !cL ∧ b = !cR))
    {k₁ k₂ : ℕ}
    (hL : IsKDNFP8 P (P.lines v).left (!cL) k₁) (hR : IsKDNFP8 P (P.lines v).right (!cR) k₂) :
    IsKDNFP8 P (.gate v) (!maj) (k₁ + k₂) := by
  intro xb hx0 htr
  rw [B2Program.trace_gate, P.eval_eq_lines] at htr
  obtain ⟨h1, h2⟩ := (hmin _ _).mp htr
  obtain ⟨S₁, hS₁, hf₁⟩ := hL xb hx0 h1
  obtain ⟨S₂, hS₂, hf₂⟩ := hR xb hx0 h2
  refine ⟨S₁ ∪ S₂, le_trans (Finset.card_union_le S₁ S₂) (Nat.add_le_add hS₁ hS₂), fun yb hy0 hm => ?_⟩
  rw [B2Program.trace_gate, P.eval_eq_lines]
  exact (hmin _ _).mpr
    ⟨hf₁ yb hy0 (fun a ha => hm a (Finset.mem_union_left _ ha)),
     hf₂ yb hy0 (fun a ha => hm a (Finset.mem_union_right _ ha))⟩

private theorem allAnd_depth_le1_kdnf_p8 {s : ℕ} (P : B2Program 513 s)
    (hnorm : ∀ u : Fin s, (P.lines u).left ≠ (P.lines u).right ∧ isEssentialB2Op (P.lines u).op = true)
    (hno0 : ∀ u : Fin s,
      (∀ a, (P.lines u).left = .input a → 1 ≤ a.val) ∧
      (∀ a, (P.lines u).right = .input a → 1 ≤ a.val))
    (hall : ∀ u : Fin s, isAndTypeB2Op (P.lines u).op = true)
    (w : B2Wire 513 s) (hd : P.wireDepths w ≤ 1) (b : Bool) :
    IsKDNFP8 P w b 1 ∨ TwoKillers1P8 P w (!b) := by
  cases w with
  | input a =>
      left
      exact isKDNFP8_of_deps P (.input a) b (by
        have h := wireDepsP8_card_le P (.input a); simp [B2Program.wireDepths] at h; exact h)
  | gate v =>
      rw [B2Program.wireDepths, P.depths_eq_lines v] at hd
      have hL0 : P.wireDepths (P.lines v).left = 0 := by omega
      have hR0 : P.wireDepths (P.lines v).right = 0 := by omega
      cases hl : (P.lines v).left with
      | gate u => rw [hl, B2Program.wireDepths] at hL0; have := P.depths_pos u; omega
      | input a =>
          cases hr : (P.lines v).right with
          | gate u => rw [hr, B2Program.wireDepths] at hR0; have := P.depths_pos u; omega
          | input c =>
              have ha1 := (hno0 v).1 a hl; have hc1 := (hno0 v).2 c hr
              have hac : a ≠ c := fun h => (hnorm v).1 (by rw [hl, hr, h])
              let a' : Fin 512 := ⟨a.val - 1, by omega⟩
              let c' : Fin 512 := ⟨c.val - 1, by omega⟩
              have hac' : a' ≠ c' := fun h => hac (Fin.ext (by have := congrArg Fin.val h; dsimp [a', c'] at this; omega))
              have ha_eq : (⟨a'.val + 1, by omega⟩ : Fin 513) = a := Fin.ext (by dsimp [a']; omega)
              have hc_eq : (⟨c'.val + 1, by omega⟩ : Fin 513) = c := Fin.ext (by dsimp [c']; omega)
              obtain ⟨cL, cR, maj, hmin⟩ := andType_unique_minority_p6 (hall v)
              by_cases hbm : b = maj
              · subst hbm
                left
                apply isKDNFP8_and_gate_maj P v hmin
                · rw [hl]; exact isKDNFP8_of_deps P (.input a) cL (by
                    have h := wireDepsP8_card_le P (.input a); simp [B2Program.wireDepths] at h; exact h)
                · rw [hr]; exact isKDNFP8_of_deps P (.input c) cR (by
                    have h := wireDepsP8_card_le P (.input c); simp [B2Program.wireDepths] at h; exact h)
              · have hbm' : b = !maj := (bool_not_eq_of_ne_p8 (Ne.symm hbm)).symm
                subst hbm'
                right; rw [Bool.not_not]
                exact ⟨a', c', hac', cL, cR,
                  fun xb _ hxa => by
                    rw [B2Program.trace_gate, P.eval_eq_lines, hl, B2Program.trace_input, ← ha_eq, hxa]
                    exact andType_ctrl_left_p6 hmin _,
                  fun xb _ hxc => by
                    rw [B2Program.trace_gate, P.eval_eq_lines, hr, B2Program.trace_input, ← hc_eq, hxc]
                    exact andType_ctrl_right_p6 hmin _⟩

private theorem allAnd_depth_le2_kdnf_p8 {s : ℕ} (P : B2Program 513 s)
    (hnorm : ∀ u : Fin s, (P.lines u).left ≠ (P.lines u).right ∧ isEssentialB2Op (P.lines u).op = true)
    (hno0 : ∀ u : Fin s,
      (∀ a, (P.lines u).left = .input a → 1 ≤ a.val) ∧
      (∀ a, (P.lines u).right = .input a → 1 ≤ a.val))
    (hall : ∀ u : Fin s, isAndTypeB2Op (P.lines u).op = true)
    (w : B2Wire 513 s) (hd : P.wireDepths w ≤ 2) (b : Bool) :
    IsKDNFP8 P w b 2 ∨ TwoKillers1P8 P w (!b) := by
  by_cases hd1 : P.wireDepths w ≤ 1
  · left
    exact isKDNFP8_of_deps P w b (le_trans (wireDepsP8_card_le P w)
      (le_trans (Nat.pow_le_pow_right (by decide) hd1) (by decide)))
  · cases w with
    | input _ => simp [B2Program.wireDepths] at hd1
    | gate v =>
        rw [B2Program.wireDepths, P.depths_eq_lines v] at hd
        have hdL : P.wireDepths (P.lines v).left ≤ 1 := by omega
        have hdR : P.wireDepths (P.lines v).right ≤ 1 := by omega
        obtain ⟨cL, cR, maj, hmin⟩ := andType_unique_minority_p6 (hall v)
        by_cases hbm : b = maj
        · subst hbm; left
          exact isKDNFP8_and_gate_maj P v hmin
            (isKDNFP8_of_deps P _ cL (le_trans (wireDepsP8_card_le P _) (le_trans (Nat.pow_le_pow_right (by decide) hdL) (by decide))))
            (isKDNFP8_of_deps P _ cR (le_trans (wireDepsP8_card_le P _) (le_trans (Nat.pow_le_pow_right (by decide) hdR) (by decide))))
        · have hbm' : b = !maj := (bool_not_eq_of_ne_p8 (Ne.symm hbm)).symm
          subst hbm'
          rcases allAnd_depth_le1_kdnf_p8 P hnorm hno0 hall (P.lines v).left hdL (!cL) with hL1 | hLtk
          · rcases allAnd_depth_le1_kdnf_p8 P hnorm hno0 hall (P.lines v).right hdR (!cR) with hR1 | hRtk
            · left; exact isKDNFP8_and_gate_min P v hmin hL1 hR1
            · right; rw [Bool.not_not]
              rw [Bool.not_not] at hRtk
              obtain ⟨a₁, a₂, h12, k₁, k₂, hf₁, hf₂⟩ := hRtk
              exact ⟨a₁, a₂, h12, k₁, k₂,
                fun xb hx0 h1 => by rw [B2Program.trace_gate, P.eval_eq_lines, hf₁ xb hx0 h1]; exact andType_ctrl_right_p6 hmin _,
                fun xb hx0 h2 => by rw [B2Program.trace_gate, P.eval_eq_lines, hf₂ xb hx0 h2]; exact andType_ctrl_right_p6 hmin _⟩
          · right; rw [Bool.not_not]
            rw [Bool.not_not] at hLtk
            obtain ⟨a₁, a₂, h12, k₁, k₂, hf₁, hf₂⟩ := hLtk
            exact ⟨a₁, a₂, h12, k₁, k₂,
              fun xb hx0 h1 => by rw [B2Program.trace_gate, P.eval_eq_lines, hf₁ xb hx0 h1]; exact andType_ctrl_left_p6 hmin _,
              fun xb hx0 h2 => by rw [B2Program.trace_gate, P.eval_eq_lines, hf₂ xb hx0 h2]; exact andType_ctrl_left_p6 hmin _⟩

private theorem allAnd_depth_le3_kdnf_p8 {s : ℕ} (P : B2Program 513 s)
    (hnorm : ∀ u : Fin s, (P.lines u).left ≠ (P.lines u).right ∧ isEssentialB2Op (P.lines u).op = true)
    (hno0 : ∀ u : Fin s,
      (∀ a, (P.lines u).left = .input a → 1 ≤ a.val) ∧
      (∀ a, (P.lines u).right = .input a → 1 ≤ a.val))
    (hall : ∀ u : Fin s, isAndTypeB2Op (P.lines u).op = true)
    (w : B2Wire 513 s) (hd : P.wireDepths w ≤ 3) (b : Bool) :
    IsKDNFP8 P w b 4 ∨ TwoKillers1P8 P w (!b) := by
  by_cases hd2 : P.wireDepths w ≤ 2
  · left
    exact isKDNFP8_of_deps P w b (le_trans (wireDepsP8_card_le P w)
      (le_trans (Nat.pow_le_pow_right (by decide) hd2) (by decide)))
  · cases w with
    | input _ => simp [B2Program.wireDepths] at hd2
    | gate v =>
        rw [B2Program.wireDepths, P.depths_eq_lines v] at hd
        have hdL : P.wireDepths (P.lines v).left ≤ 2 := by omega
        have hdR : P.wireDepths (P.lines v).right ≤ 2 := by omega
        obtain ⟨cL, cR, maj, hmin⟩ := andType_unique_minority_p6 (hall v)
        by_cases hbm : b = maj
        · subst hbm; left
          exact isKDNFP8_and_gate_maj P v hmin
            (isKDNFP8_of_deps P _ cL (le_trans (wireDepsP8_card_le P _) (le_trans (Nat.pow_le_pow_right (by decide) hdL) (by decide))))
            (isKDNFP8_of_deps P _ cR (le_trans (wireDepsP8_card_le P _) (le_trans (Nat.pow_le_pow_right (by decide) hdR) (by decide))))
        · have hbm' : b = !maj := (bool_not_eq_of_ne_p8 (Ne.symm hbm)).symm
          subst hbm'
          rcases allAnd_depth_le2_kdnf_p8 P hnorm hno0 hall (P.lines v).left hdL (!cL) with hL2 | hLtk
          · rcases allAnd_depth_le2_kdnf_p8 P hnorm hno0 hall (P.lines v).right hdR (!cR) with hR2 | hRtk
            · left; exact isKDNFP8_and_gate_min P v hmin hL2 hR2
            · right; rw [Bool.not_not]
              rw [Bool.not_not] at hRtk
              obtain ⟨a₁, a₂, h12, k₁, k₂, hf₁, hf₂⟩ := hRtk
              exact ⟨a₁, a₂, h12, k₁, k₂,
                fun xb hx0 h1 => by rw [B2Program.trace_gate, P.eval_eq_lines, hf₁ xb hx0 h1]; exact andType_ctrl_right_p6 hmin _,
                fun xb hx0 h2 => by rw [B2Program.trace_gate, P.eval_eq_lines, hf₂ xb hx0 h2]; exact andType_ctrl_right_p6 hmin _⟩
          · right; rw [Bool.not_not]
            rw [Bool.not_not] at hLtk
            obtain ⟨a₁, a₂, h12, k₁, k₂, hf₁, hf₂⟩ := hLtk
            exact ⟨a₁, a₂, h12, k₁, k₂,
              fun xb hx0 h1 => by rw [B2Program.trace_gate, P.eval_eq_lines, hf₁ xb hx0 h1]; exact andType_ctrl_left_p6 hmin _,
              fun xb hx0 h2 => by rw [B2Program.trace_gate, P.eval_eq_lines, hf₂ xb hx0 h2]; exact andType_ctrl_left_p6 hmin _⟩

private theorem b2_exact_allAnd_depth_ge_5_p8 {s : ℕ}
    (Cmat : B2Circuit 513 256) (hCmat : SolvesSecpExactB2 Cmat)
    (P : B2Program 513 s) (neg : Fin 256 → Bool) (gOut : Fin 256 → Fin s)
    (hnorm : ∀ u : Fin s, (P.lines u).left ≠ (P.lines u).right ∧ isEssentialB2Op (P.lines u).op = true)
    (hno0 : ∀ u : Fin s,
      (∀ a, (P.lines u).left = .input a → 1 ≤ a.val) ∧
      (∀ a, (P.lines u).right = .input a → 1 ≤ a.val))
    (hall : ∀ u : Fin s, isAndTypeB2Op (P.lines u).op = true)
    (htrace_out : ∀ (x : ZMod Secp256k1.n), x ≠ 0 → ∀ j : Fin 256,
      P.trace (encodeSecpPoint (x • Secp256k1.gen)) (.gate (gOut j)) =
        xor (neg j) (Cmat.eval (encodeSecpPoint (x • Secp256k1.gen)) j))
    (j : Fin 256) :
    5 ≤ P.depths (gOut j) := by
  by_contra hlt
  have hle4 : P.depths (gOut j) ≤ 4 := by omega
  rw [P.depths_eq_lines (gOut j)] at hle4
  have hdL : P.wireDepths (P.lines (gOut j)).left ≤ 3 := by omega
  have hdR : P.wireDepths (P.lines (gOut j)).right ≤ 3 := by omega
  obtain ⟨cL, cR, maj, hmin⟩ := andType_unique_minority_p6 (hall (gOut j))
  -- Helper: if `w` of depth `≤ 3` determines `gOut j` on all `x ≠ 0` via some `f : Bool → Bool`, contradiction!
  have hkill_unary : ∀ (w : B2Wire 513 s) (_ : P.wireDepths w ≤ 3) (f : Bool → Bool),
      (∀ x : ZMod Secp256k1.n, x ≠ 0 →
        Cmat.eval (encodeSecpPoint (x • Secp256k1.gen)) j =
          f (P.trace (encodeSecpPoint (x • Secp256k1.gen)) w)) → False := by
    intro w hdw f hfw
    let x₀ : ZMod Secp256k1.n := 1
    have hx₀ : x₀ ≠ 0 := one_ne_zero
    let b₀ : Bool := P.trace (encodeSecpPoint (x₀ • Secp256k1.gen)) w
    rcases allAnd_depth_le3_kdnf_p8 P hnorm hno0 hall w hdw b₀ with hkdnf | htk
    · obtain ⟨S, hS, hforce⟩ := hkdnf (encodeSecpPoint (x₀ • Secp256k1.gen))
        (b2_encodeSecpPoint_bit0_true_of_ne_zero hx₀) rfl
      apply finset4_cannot_force_output_p8 Cmat hCmat j S hS
        (fun a => encodeSecpPoint (x₀ • Secp256k1.gen) ⟨a.val + 1, by omega⟩) (f b₀)
      intro x hx hmatch
      rw [hfw x hx, hforce _ (b2_encodeSecpPoint_bit0_true_of_ne_zero hx) hmatch]
    · obtain ⟨a₁, _, _, k₁, _, hf₁, _⟩ := htk
      apply finset4_cannot_force_output_p8 Cmat hCmat j {a₁} (by simp) (fun _ => k₁) (f (!b₀))
      intro x hx hmatch
      rw [hfw x hx, hf₁ _ (b2_encodeSecpPoint_bit0_true_of_ne_zero hx) (hmatch a₁ (by simp))]
  -- Helper: if `IsKDNFP8` holds for `(w, cw)` where `w = cw` kills `gOut j`, and `w = !cw` makes `gOut j` unary in `w'`:
  have hkill_side : ∀ (w w' : B2Wire 513 s) (cw : Bool) (hfw : Bool → Bool),
      P.wireDepths w' ≤ 3 → IsKDNFP8 P w cw 4 →
      (∀ x : ZMod Secp256k1.n, x ≠ 0 →
        P.trace (encodeSecpPoint (x • Secp256k1.gen)) w = cw →
        Cmat.eval (encodeSecpPoint (x • Secp256k1.gen)) j = xor (neg j) maj) →
      (∀ x : ZMod Secp256k1.n, x ≠ 0 →
        P.trace (encodeSecpPoint (x • Secp256k1.gen)) w = !cw →
        Cmat.eval (encodeSecpPoint (x • Secp256k1.gen)) j =
          hfw (P.trace (encodeSecpPoint (x • Secp256k1.gen)) w')) → False := by
    intro w w' cw hfw hdw' hkdnf hctrl hunary
    by_cases hex : ∃ x₀ : ZMod Secp256k1.n, x₀ ≠ 0 ∧
        P.trace (encodeSecpPoint (x₀ • Secp256k1.gen)) w = cw
    · obtain ⟨x₀, hx₀, hw₀⟩ := hex
      obtain ⟨S, hS, hforce⟩ := hkdnf (encodeSecpPoint (x₀ • Secp256k1.gen))
        (b2_encodeSecpPoint_bit0_true_of_ne_zero hx₀) hw₀
      apply finset4_cannot_force_output_p8 Cmat hCmat j S hS
        (fun a => encodeSecpPoint (x₀ • Secp256k1.gen) ⟨a.val + 1, by omega⟩) (xor (neg j) maj)
      intro x hx hmatch
      exact hctrl x hx (hforce _ (b2_encodeSecpPoint_bit0_true_of_ne_zero hx) hmatch)
    · push Not at hex
      exact hkill_unary w' hdw' hfw fun x hx =>
        hunary x hx (bool_not_eq_of_ne_p8 (Ne.symm (hex x hx))).symm
  rcases allAnd_depth_le3_kdnf_p8 P hnorm hno0 hall (P.lines (gOut j)).left hdL cL with hL4 | hLtk
  · exact hkill_side (P.lines (gOut j)).left (P.lines (gOut j)).right cL
      (fun br => xor (neg j) ((P.lines (gOut j)).op (!cL) br)) hdR hL4
      (fun x hx hL => by
        have htr := htrace_out x hx j
        rw [B2Program.trace_gate, P.eval_eq_lines, hL, andType_ctrl_left_p6 hmin] at htr
        exact (bool_xor_eq_iff (neg j) _ _).mp htr.symm)
      (fun x hx hL => by
        have htr := htrace_out x hx j
        rw [B2Program.trace_gate, P.eval_eq_lines, hL] at htr
        exact (bool_xor_eq_iff (neg j) _ _).mp htr.symm)
  · rcases allAnd_depth_le3_kdnf_p8 P hnorm hno0 hall (P.lines (gOut j)).right hdR cR with hR4 | hRtk
    · exact hkill_side (P.lines (gOut j)).right (P.lines (gOut j)).left cR
        (fun bl => xor (neg j) ((P.lines (gOut j)).op bl (!cR))) hdL hR4
        (fun x hx hR => by
          have htr := htrace_out x hx j
          rw [B2Program.trace_gate, P.eval_eq_lines, hR, andType_ctrl_right_p6 hmin] at htr
          exact (bool_xor_eq_iff (neg j) _ _).mp htr.symm)
        (fun x hx hR => by
          have htr := htrace_out x hx j
          rw [B2Program.trace_gate, P.eval_eq_lines, hR] at htr
          exact (bool_xor_eq_iff (neg j) _ _).mp htr.symm)
    · obtain ⟨u₁, _, _, k₁, _, hf₁, _⟩ := hLtk
      obtain ⟨v₁, v₂, hv12, l₁, l₂, hg₁, hg₂⟩ := hRtk
      have hpair : ∃ (a c : Fin 512), a ≠ c ∧ ∃ (ca cc : Bool), ∀ x : ZMod Secp256k1.n, x ≠ 0 →
          encodeSecpPoint (x • Secp256k1.gen) ⟨a.val + 1, by omega⟩ = ca →
          encodeSecpPoint (x • Secp256k1.gen) ⟨c.val + 1, by omega⟩ = cc →
          P.trace (encodeSecpPoint (x • Secp256k1.gen)) (P.lines (gOut j)).left = !cL ∧
          P.trace (encodeSecpPoint (x • Secp256k1.gen)) (P.lines (gOut j)).right = !cR := by
        by_cases huv : u₁ = v₁
        · exact ⟨u₁, v₂, by rwa [huv], k₁, l₂, fun x hx h1 h2 =>
            ⟨hf₁ _ (b2_encodeSecpPoint_bit0_true_of_ne_zero hx) h1,
             hg₂ _ (b2_encodeSecpPoint_bit0_true_of_ne_zero hx) h2⟩⟩
        · exact ⟨u₁, v₁, huv, k₁, l₁, fun x hx h1 h2 =>
            ⟨hf₁ _ (b2_encodeSecpPoint_bit0_true_of_ne_zero hx) h1,
             hg₁ _ (b2_encodeSecpPoint_bit0_true_of_ne_zero hx) h2⟩⟩
      obtain ⟨a, c, hac, ca, cc, hboth⟩ := hpair
      apply finset4_cannot_force_output_p8 Cmat hCmat j {a, c}
        (le_trans Finset.card_le_two (by decide)) (fun u => if u = a then ca else cc) (xor (neg j) (!maj))
      intro x hx hmatch
      have h1 : encodeSecpPoint (x • Secp256k1.gen) ⟨a.val + 1, by omega⟩ = ca := by
        simpa using hmatch a (by simp)
      have h2 : encodeSecpPoint (x • Secp256k1.gen) ⟨c.val + 1, by omega⟩ = cc := by
        simpa [hac.symm] using hmatch c (by simp)
      obtain ⟨hL, hR⟩ := hboth x hx h1 h2
      have htr := htrace_out x hx j
      rw [B2Program.trace_gate, P.eval_eq_lines, hL, hR, (hmin (!cL) (!cR)).mpr ⟨rfl, rfl⟩] at htr
      exact (bool_xor_eq_iff (neg j) _ _).mp htr.symm

/-- **UNCONDITIONAL ZERO-LINEAR `B_2` EVERY-OUTPUT DEPTH BREAKTHROUGH (`5 ≤ C.outputDepths j`):**
In ANY zero-linear `B2Circuit 513 256` (`C.linearGateCount = 0`) solving exact 256-bit `secp256k1`
ECDLP, EVERY SINGLE ONE of the 256 output bits has depth **at least `5`** (`+1` full depth layer
past Push #7's `4`)! -/
theorem secp256k1_exact_b2_noLinear_every_output_depth_ge_5 (C : B2Circuit 513 256)
    (hC : SolvesSecpExactB2 C) (hlin0 : C.linearGateCount = 0) (j : Fin 256) :
    5 ≤ C.outputDepths j := by
  let S := b2SimplifyProgram (idSymInMap 513) C.program
  have hS_norm := b2SimplifyProgramOv_normalized (idSymInMap 513) (fun _ => none) C.program
  have hS_lin0 : S.program.linearGateCount = 0 := by
    have h := b2SimplifyProgramOv_linear_add_eliminated (idSymInMap 513) (fun _ => none) C.program
    change S.program.linearGateCount + (C.program.linearGates ∩ S.eliminated).card = C.linearGateCount at h
    omega
  have hS_allAnd : ∀ u : Fin S.size, isAndTypeB2Op (S.program.lines u).op = true := by
    intro u
    rcases (isEssentialB2Op_iff_linear_or_andType _).mp (hS_norm u).2 with hlin | hand
    · exfalso
      have hpos : 0 < S.program.linearGateCount :=
        Finset.card_pos.mpr ⟨u, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlin⟩⟩
      omega
    · exact hand
  have hS_sym : SolvesSecpExactB2Sym S.program (fun i => S.env (C.outputs i)) := fun x => by
    have hx := hC x; unfold solvesSecpAtB2 at hx
    have hfun : (fun i => (S.env (C.outputs i)).eval S.program (encodeSecpPoint (x • Secp256k1.gen))) =
        C.eval (encodeSecpPoint (x • Secp256k1.gen)) := by
      funext i
      have hs := b2SimplifyProgramOv_sound (idSymInMap 513) (fun _ => none) C.program
        (encodeSecpPoint (x • Secp256k1.gen)) (fun _ _ h => by cases h) (C.outputs i)
      have hin : (fun a => (idSymInMap 513 a).eval .empty (encodeSecpPoint (x • Secp256k1.gen))) =
          encodeSecpPoint (x • Secp256k1.gen) := by funext a; simp [idSymInMap, B2SymWire.eval]
      rw [hin] at hs; exact hs
    rw [hfun]; exact hx
  obtain ⟨Cmat, hCmat, _, _, Q, neg, gOut, _, _, _, hnorm, hno0, htrace_out, hdep, hallQ⟩ :=
    b2_sym_simplify_p8 S.program (fun i => S.env (C.outputs i)) hS_sym
  have h5 := b2_exact_allAnd_depth_ge_5_p8 Cmat hCmat Q neg gOut hnorm hno0 (hallQ hS_allAnd) htrace_out j
  have hS_dep := b2SimplifyProgramOv_wireDepths_le_p8 (idSymInMap 513) (fun _ => none) C.program (C.outputs j)
  exact le_trans h5 (le_trans (hdep j) hS_dep)

/-- **UNCONDITIONAL ZERO-LINEAR `B_2` DEPTH BREAKTHROUGH (`5 ≤ C.depth`):** -/
theorem secp256k1_exact_b2_noLinear_depth_ge_5 (C : B2Circuit 513 256)
    (hC : SolvesSecpExactB2 C) (hlin0 : C.linearGateCount = 0) :
    5 ≤ C.depth :=
  le_trans (secp256k1_exact_b2_noLinear_every_output_depth_ge_5 C hC hlin0 ⟨0, by decide⟩)
    (C.outputDepths_le_depth ⟨0, by decide⟩)

/-- **UNCONDITIONAL RAW `U_2` EVERY-OUTPUT DEPTH BREAKTHROUGH (`5 ≤ C.outputDepths j`):**
In ANY unrestricted `Cslib` De Morgan `BoolCircuit 513 256` solving Bitcoin's exact 256-bit
`secp256k1` ECDLP, EVERY SINGLE ONE of the 256 output bits has depth **at least `5`**
(even ignoring all `.not` gates, `+1` full layer past Push #7's `4`)! -/
theorem secp256k1_exact_u2_every_output_depth_ge_5 (C : BoolCircuit 513 256)
    (hC : SolvesSecpExact C) (j : Fin 256) :
    5 ≤ C.outputDepths j := by
  let acc := boolProgramToB2Acc C.program
  have hsym : SolvesSecpExactB2Sym acc.program (fun i => acc.env (C.outputs i)) := fun x => by
    have hx := hC x; unfold solvesSecpAt at hx
    have hfun : (fun i => (acc.env (C.outputs i)).eval acc.program (encodeSecpPoint (x • Secp256k1.gen))) =
        evalBool C (encodeSecpPoint (x • Secp256k1.gen)) := by
      funext i; exact boolProgramToB2Acc_sound C.program (encodeSecpPoint (x • Secp256k1.gen)) (C.outputs i)
    rw [hfun]; exact hx
  have hall := boolProgramToB2Acc_allAndType C.program
  obtain ⟨Cmat, hCmat, _, _, Q, neg, gOut, _, _, _, hnorm, hno0, htrace_out, hdep, hallQ⟩ :=
    b2_sym_simplify_p8 acc.program (fun i => acc.env (C.outputs i)) hsym
  have h5 := b2_exact_allAnd_depth_ge_5_p8 Cmat hCmat Q neg gOut hnorm hno0 (hallQ hall) htrace_out j
  have hacc_dep := boolProgramToB2Acc_wireDepths_le_p8 C.program (C.outputs j)
  exact le_trans h5 (le_trans (hdep j) hacc_dep)

/-- **UNCONDITIONAL RAW `U_2` DEPTH BREAKTHROUGH (`5 ≤ C.depth`):**
Every unrestricted `Cslib` De Morgan `BoolCircuit 513 256` solving Bitcoin's exact 256-bit
`secp256k1` ECDLP has depth **at least `5`**! -/
theorem secp256k1_exact_u2_depth_ge_5 (C : BoolCircuit 513 256) (hC : SolvesSecpExact C) :
    5 ≤ C.depth :=
  le_trans (secp256k1_exact_u2_every_output_depth_ge_5 C hC ⟨0, by decide⟩)
    (Circuit.outputDepths_le_depth C ⟨0, by decide⟩)

/-! ## Section S: Shared Structural & Combinatorial Library for Size Breakthroughs (Parts 2 & 3) -/

/-! ### S1. Exact-ECDLP Forcing Wrappers -/

private theorem card_insert3_le_10_p8 {α : Type*} [DecidableEq α] (a b c : α) :
    ({a, b, c} : Finset α).card ≤ 10 := by
  calc ({a, b, c} : Finset α).card
      ≤ ({b, c} : Finset α).card + 1 := Finset.card_insert_le _ _
    _ ≤ 2 + 1 := Nat.add_le_add_right Finset.card_le_two 1
    _ ≤ 10 := by decide

private theorem card_insert4_le_10_p8 {α : Type*} [DecidableEq α] (a b c d : α) :
    ({a, b, c, d} : Finset α).card ≤ 10 := by
  calc ({a, b, c, d} : Finset α).card
      ≤ ({b, c, d} : Finset α).card + 1 := Finset.card_insert_le _ _
    _ ≤ ({c, d} : Finset α).card + 1 + 1 := Nat.add_le_add_right (Finset.card_insert_le _ _) 1
    _ ≤ 2 + 1 + 1 := Nat.add_le_add_right (Nat.add_le_add_right Finset.card_le_two 1) 1
    _ ≤ 10 := by decide

private theorem all_k_outputs_forbid_p8
    (Cmat : B2Circuit 513 256) (hCmat : SolvesSecpExactB2 Cmat)
    (J : Finset (Fin 256)) (hJ : J.card ≤ 10) (f : Fin 256 → Bool)
    (hforb : ∀ x : ZMod Secp256k1.n, x ≠ 0 →
      (∀ j ∈ J, Cmat.eval (encodeSecpPoint (x • Secp256k1.gen)) j = f j) → False) :
    False := by
  obtain ⟨k, hlo, hhi, hk⟩ := secp256k1_exact_all_k_outputs J hJ f
  exact hforb (k : ZMod Secp256k1.n) (zmod_ne_zero_of_unique_range_p8 hlo hhi) fun j hj => by
    rw [exact_b2_eval_at_unique_p8 Cmat hCmat hlo hhi j]; exact hk j hj

private theorem all4_output_pair_p8 (j₁ j₂ : Fin 256) (h : j₁ ≠ j₂) (b₁ b₂ : Bool) :
    ∃ k : ℕ, 2 ^ 256 - Secp256k1.n ≤ k ∧ k < Secp256k1.n ∧
      k.testBit j₁.val = b₁ ∧ k.testBit j₂.val = b₂ := by
  have hJ : ({j₁, j₂} : Finset (Fin 256)).card ≤ 10 :=
    le_trans (Finset.card_le_two (a := j₁) (b := j₂)) (by decide)
  obtain ⟨k, hlo, hhi, hk⟩ :=
    secp256k1_exact_all_k_outputs {j₁, j₂} hJ (fun j => if j = j₁ then b₁ else b₂)
  exact ⟨k, hlo, hhi, by simpa using hk j₁ (by simp), by simpa [Ne.symm h] using hk j₂ (by simp)⟩

private theorem all8_output_triple_p8 (j₁ j₂ j₃ : Fin 256)
    (h12 : j₁ ≠ j₂) (h13 : j₁ ≠ j₃) (h23 : j₂ ≠ j₃) (b₁ b₂ b₃ : Bool) :
    ∃ k : ℕ, 2 ^ 256 - Secp256k1.n ≤ k ∧ k < Secp256k1.n ∧
      k.testBit j₁.val = b₁ ∧ k.testBit j₂.val = b₂ ∧ k.testBit j₃.val = b₃ := by
  obtain ⟨k, hlo, hhi, hk⟩ := secp256k1_exact_all_k_outputs {j₁, j₂, j₃}
    (card_insert3_le_10_p8 j₁ j₂ j₃) (fun j => if j = j₁ then b₁ else if j = j₂ then b₂ else b₃)
  exact ⟨k, hlo, hhi,
    by simpa using hk j₁ (by simp),
    by simpa [Ne.symm h12] using hk j₂ (by simp),
    by simpa [Ne.symm h13, Ne.symm h23] using hk j₃ (by simp)⟩

private theorem single_coord_cannot_force_output_p8
    (Cmat : B2Circuit 513 256) (hCmat : SolvesSecpExactB2 Cmat)
    (j : Fin 256) (a : Fin 513) (ha1 : 1 ≤ a.val) (ca target : Bool)
    (hforce : ∀ x : ZMod Secp256k1.n, x ≠ 0 →
      encodeSecpPoint (x • Secp256k1.gen) a = ca →
      Cmat.eval (encodeSecpPoint (x • Secp256k1.gen)) j = target) :
    False :=
  finset4_513_cannot_force_output_p8 Cmat hCmat j {a} (by simp [ha1]) (by simp) (fun _ => ca) target
    fun x hx hm => hforce x hx (hm a (by simp))

private theorem pair_coord_cannot_force_output_p8
    (Cmat : B2Circuit 513 256) (hCmat : SolvesSecpExactB2 Cmat)
    (j : Fin 256) (a b : Fin 513) (ha1 : 1 ≤ a.val) (hb1 : 1 ≤ b.val) (hab : a ≠ b)
    (ca cb target : Bool)
    (hforce : ∀ x : ZMod Secp256k1.n, x ≠ 0 →
      encodeSecpPoint (x • Secp256k1.gen) a = ca →
      encodeSecpPoint (x • Secp256k1.gen) b = cb →
      Cmat.eval (encodeSecpPoint (x • Secp256k1.gen)) j = target) :
    False :=
  finset4_513_cannot_force_output_p8 Cmat hCmat j {a, b}
    (fun u hu => by simp at hu; rcases hu with rfl | rfl <;> assumption)
    (le_trans Finset.card_le_two (by decide)) (fun u => if u = a then ca else cb) target
    fun x hx hm => hforce x hx (by simpa using hm a (by simp)) (by simpa [hab.symm] using hm b (by simp))

private theorem out_coord_cannot_force_output_p8
    (Cmat : B2Circuit 513 256) (hCmat : SolvesSecpExactB2 Cmat)
    (j₁ j₂ : Fin 256) (h12 : j₁ ≠ j₂) (a : Fin 513) (ha1 : 1 ≤ a.val) (s₂ ca target : Bool)
    (hforce : ∀ x : ZMod Secp256k1.n, x ≠ 0 →
      Cmat.eval (encodeSecpPoint (x • Secp256k1.gen)) j₂ = s₂ →
      encodeSecpPoint (x • Secp256k1.gen) a = ca →
      Cmat.eval (encodeSecpPoint (x • Secp256k1.gen)) j₁ = target) :
    False :=
  pair_out_finset3_cannot_force_output_p8 Cmat hCmat j₁ j₂ h12 {a} (by simp [ha1]) (by simp)
    (fun _ => ca) s₂ target fun x hx h2 hm => hforce x hx h2 (hm a (by simp))

private theorem out_pair_coord_cannot_force_output_p8
    (Cmat : B2Circuit 513 256) (hCmat : SolvesSecpExactB2 Cmat)
    (j₁ j₂ : Fin 256) (h12 : j₁ ≠ j₂) (a b : Fin 513) (ha1 : 1 ≤ a.val) (hb1 : 1 ≤ b.val)
    (hab : a ≠ b) (s₂ ca cb target : Bool)
    (hforce : ∀ x : ZMod Secp256k1.n, x ≠ 0 →
      Cmat.eval (encodeSecpPoint (x • Secp256k1.gen)) j₂ = s₂ →
      encodeSecpPoint (x • Secp256k1.gen) a = ca →
      encodeSecpPoint (x • Secp256k1.gen) b = cb →
      Cmat.eval (encodeSecpPoint (x • Secp256k1.gen)) j₁ = target) :
    False :=
  pair_out_finset3_cannot_force_output_p8 Cmat hCmat j₁ j₂ h12 {a, b}
    (fun u hu => by simp at hu; rcases hu with rfl | rfl <;> assumption)
    (le_trans Finset.card_le_two (by decide)) (fun u => if u = a then ca else cb) s₂ target
    fun x hx h2 hm => hforce x hx h2 (by simpa using hm a (by simp)) (by simpa [hab.symm] using hm b (by simp))

private theorem two_out_coord_cannot_force_output_p8
    (Cmat : B2Circuit 513 256) (hCmat : SolvesSecpExactB2 Cmat)
    (j₁ j₂ j₃ : Fin 256) (h12 : j₁ ≠ j₂) (h13 : j₁ ≠ j₃) (h23 : j₂ ≠ j₃)
    (a : Fin 513) (ha1 : 1 ≤ a.val) (s₂ s₃ ca target : Bool)
    (hforce : ∀ x : ZMod Secp256k1.n, x ≠ 0 →
      Cmat.eval (encodeSecpPoint (x • Secp256k1.gen)) j₂ = s₂ →
      Cmat.eval (encodeSecpPoint (x • Secp256k1.gen)) j₃ = s₃ →
      encodeSecpPoint (x • Secp256k1.gen) a = ca →
      Cmat.eval (encodeSecpPoint (x • Secp256k1.gen)) j₁ = target) :
    False := by
  let a' : Fin 512 := ⟨a.val - 1, by omega⟩
  have ha_eq : (⟨a'.val + 1, by omega⟩ : Fin 513) = a := Fin.ext (show a'.val + 1 = a.val by dsimp [a']; omega)
  obtain ⟨k, hlo, hhi, hk1, hk2, hk3, hxa⟩ :=
    secp256k1_exact_all16_triple_output_coord j₁ j₂ j₃ h12 h13 h23 a' (!target) s₂ s₃ ca
  rw [ha_eq] at hxa
  have hne0 := zmod_ne_zero_of_unique_range_p8 hlo hhi
  have hf := hforce (k : ZMod Secp256k1.n) hne0
    (by rw [exact_b2_eval_at_unique_p8 Cmat hCmat hlo hhi j₂, hk2])
    (by rw [exact_b2_eval_at_unique_p8 Cmat hCmat hlo hhi j₃, hk3]) hxa
  rw [exact_b2_eval_at_unique_p8 Cmat hCmat hlo hhi j₁, hk1] at hf
  cases target <;> cases hf

/-! ### S2. Shared Pure Combinatorial Lemmas -/

private theorem gateDirectInputsP6_card_le_two_p8 {n s : ℕ} (P : B2Program n s) (u : Fin s) :
    (gateDirectInputsP6 P u).card ≤ 2 := by
  unfold gateDirectInputsP6
  cases (P.lines u).left with
  | gate _ => cases (P.lines u).right <;> simp
  | input a =>
      cases (P.lines u).right with
      | gate _ => simp
      | input b => by_cases hab : a = b <;> simp [hab]

private theorem essential_surjective_p8 {op : B2Op} (hess : isEssentialB2Op op = true) (t : Bool) :
    ∃ a b : Bool, op a b = t := by
  by_contra h
  push Not at h
  have hconst : ∀ a b : Bool, op a b = !t := fun a b => (bool_not_eq_of_ne_p8 (Ne.symm (h a b))).symm
  unfold isEssentialB2Op at hess
  simp only [Bool.and_eq_true] at hess
  have h00 := hconst false false; have h01 := hconst false true
  have h10 := hconst true false; have h11 := hconst true true
  cases t <;> simp [h00, h01, h10, h11] at hess

private theorem outdeg1_clique_le_3_p8 {α : Type*} [DecidableEq α]
    (T : Finset α) (f : α → α)
    (h : ∀ x ∈ T, ∀ y ∈ T, x ≠ y → f x = y ∨ f y = x) :
    T.card ≤ 3 := by
  have hsub : T.offDiag ⊆ (T.image fun x => (x, f x)) ∪ (T.image fun y => (f y, y)) := by
    intro p hp
    rcases Finset.mem_offDiag.mp hp with ⟨h1, h2, hne⟩
    rcases h p.1 h1 p.2 h2 hne with hfx | hfy
    · exact Finset.mem_union_left _ (Finset.mem_image.mpr ⟨p.1, h1, Prod.ext rfl hfx⟩)
    · exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨p.2, h2, Prod.ext hfy rfl⟩)
  have hle : T.offDiag.card ≤ 2 * T.card := by
    calc T.offDiag.card
        ≤ ((T.image fun x => (x, f x)) ∪ (T.image fun y => (f y, y))).card := Finset.card_le_card hsub
      _ ≤ (T.image fun x => (x, f x)).card + (T.image fun y => (f y, y)).card := Finset.card_union_le _ _
      _ ≤ T.card + T.card := Nat.add_le_add Finset.card_image_le Finset.card_image_le
      _ = 2 * T.card := by omega
  rw [Finset.offDiag_card] at hle
  by_contra hgt
  have h4 : 4 ≤ T.card := by omega
  have hsq : 4 * T.card ≤ T.card * T.card := Nat.mul_le_mul_right T.card h4
  omega

private theorem two_andType_forbid_pair_p8 (op₁ op₂ : Bool → Bool → Bool)
    (h₁ : isAndTypeB2Op op₁ = true) (h₂ : isAndTypeB2Op op₂ = true) :
    ∃ b₁ b₂ : Bool, ∀ x y : Bool, ¬ (op₁ x y = b₁ ∧ op₂ x y = b₂) := by
  obtain ⟨cL₁, cR₁, m₁, hm₁⟩ := andType_unique_minority_p6 h₁
  obtain ⟨cL₂, cR₂, m₂, hm₂⟩ := andType_unique_minority_p6 h₂
  by_cases hsame : cL₁ = cL₂ ∧ cR₁ = cR₂
  · refine ⟨!m₁, m₂, fun x y ⟨h1, h2⟩ => ?_⟩
    obtain ⟨hx, hy⟩ := (hm₁ x y).mp h1
    have h2' : op₂ x y = !m₂ := (hm₂ x y).mpr ⟨hx.trans (congrArg Bool.not hsame.1), hy.trans (congrArg Bool.not hsame.2)⟩
    rw [h2] at h2'; cases m₂ <;> cases h2'
  · refine ⟨!m₁, !m₂, fun x y ⟨h1, h2⟩ => ?_⟩
    obtain ⟨hx₁, hy₁⟩ := (hm₁ x y).mp h1
    obtain ⟨hx₂, hy₂⟩ := (hm₂ x y).mp h2
    have hL : cL₁ = cL₂ := by
      have h : (!cL₁) = (!cL₂) := hx₁.symm.trans hx₂
      cases cL₁ <;> cases cL₂ <;> first | rfl | cases h
    have hR : cR₁ = cR₂ := by
      have h : (!cR₁) = (!cR₂) := hy₁.symm.trans hy₂
      cases cR₁ <;> cases cR₂ <;> first | rfl | cases h
    exact hsame ⟨hL, hR⟩

private theorem two_andType_forbid_pair_trace_p8 {s : ℕ} (P : B2Program 513 s)
    {z₁ z₂ a b : Fin s}
    (hand₁ : isAndTypeB2Op (P.lines z₁).op = true)
    (hand₂ : isAndTypeB2Op (P.lines z₂).op = true)
    (hch₁ : ((P.lines z₁).left = .gate a ∧ (P.lines z₁).right = .gate b) ∨
            ((P.lines z₁).left = .gate b ∧ (P.lines z₁).right = .gate a))
    (hch₂ : ((P.lines z₂).left = .gate a ∧ (P.lines z₂).right = .gate b) ∨
            ((P.lines z₂).left = .gate b ∧ (P.lines z₂).right = .gate a)) :
    ∃ b₁ b₂ : Bool, ∀ xb : Fin 513 → Bool,
      ¬ (P.trace xb (.gate z₁) = b₁ ∧ P.trace xb (.gate z₂) = b₂) := by
  have hnorm : ∀ (z : Fin s), isAndTypeB2Op (P.lines z).op = true →
      (((P.lines z).left = .gate a ∧ (P.lines z).right = .gate b) ∨
       ((P.lines z).left = .gate b ∧ (P.lines z).right = .gate a)) →
      ∃ ca cb m : Bool, ∀ xb : Fin 513 → Bool,
        P.trace xb (.gate z) = !m ↔ (P.trace xb (.gate a) = !ca ∧ P.trace xb (.gate b) = !cb) := by
    intro z hand hch
    obtain ⟨cL, cR, m, hm⟩ := andType_unique_minority_p6 hand
    rcases hch with ⟨hL, hR⟩ | ⟨hL, hR⟩
    · exact ⟨cL, cR, m, fun xb => by rw [B2Program.trace_gate, P.eval_eq_lines, hL, hR]; exact hm _ _⟩
    · exact ⟨cR, cL, m, fun xb => by rw [B2Program.trace_gate, P.eval_eq_lines, hL, hR]; exact (hm _ _).trans and_comm⟩
  obtain ⟨ca₁, cb₁, m₁, hm₁⟩ := hnorm z₁ hand₁ hch₁
  obtain ⟨ca₂, cb₂, m₂, hm₂⟩ := hnorm z₂ hand₂ hch₂
  by_cases hsame : ca₁ = ca₂ ∧ cb₁ = cb₂
  · refine ⟨!m₁, m₂, fun xb ⟨h1, h2⟩ => ?_⟩
    obtain ⟨ha, hb⟩ := (hm₁ xb).mp h1
    have h2' := (hm₂ xb).mpr ⟨ha.trans (congrArg Bool.not hsame.1), hb.trans (congrArg Bool.not hsame.2)⟩
    rw [h2] at h2'; cases m₂ <;> cases h2'
  · refine ⟨!m₁, !m₂, fun xb ⟨h1, h2⟩ => ?_⟩
    obtain ⟨ha₁, hb₁⟩ := (hm₁ xb).mp h1
    obtain ⟨ha₂, hb₂⟩ := (hm₂ xb).mp h2
    have hA : ca₁ = ca₂ := by have h := ha₁.symm.trans ha₂; cases ca₁ <;> cases ca₂ <;> first | rfl | cases h
    have hB : cb₁ = cb₂ := by have h := hb₁.symm.trans hb₂; cases cb₁ <;> cases cb₂ <;> first | rfl | cases h
    exact hsame ⟨hA, hB⟩

private theorem star_exact_card_p8 {α : Type*} [DecidableEq α]
    (E : Finset α) (fL fR : α → α)
    (hneq : ∀ u ∈ E, fL u ≠ fR u)
    (hno_two_deg2 : ∀ u ∈ E,
      ¬ (2 ≤ (E.filter fun w => fL w = fL u ∨ fR w = fL u).card ∧
         2 ≤ (E.filter fun w => fL w = fR u ∨ fR w = fR u).card))
    (V : Finset α) (deg : α → ℕ) (H E_iso : Finset α)
    (hV_def : V = E.biUnion fun u => {fL u, fR u})
    (hdeg_def : deg = fun z => (E.filter fun w => fL w = z ∨ fR w = z).card)
    (hH_def : H = V.filter fun z => 2 ≤ deg z)
    (hEiso_def : E_iso = E.filter fun u => deg (fL u) = 1 ∧ deg (fR u) = 1) :
    V.card = E.card + E_iso.card + H.card ∧
    (H = ∅ → E = E_iso) ∧
    (∀ u ∈ E \ E_iso,
      (fL u ∈ H ∧ fR u ∈ V ∧ fR u ∉ H ∧ deg (fR u) = 1) ∨
      (fR u ∈ H ∧ fL u ∈ V ∧ fL u ∉ H ∧ deg (fL u) = 1)) := by
  subst hEiso_def; subst hH_def; subst hdeg_def; subst hV_def
  let V : Finset α := E.biUnion fun u => {fL u, fR u}
  let deg : α → ℕ := fun z => (E.filter fun w => fL w = z ∨ fR w = z).card
  let H : Finset α := V.filter fun z => 2 ≤ deg z
  let E_iso : Finset α := E.filter fun u => deg (fL u) = 1 ∧ deg (fR u) = 1
  change V.card = E.card + E_iso.card + H.card ∧
    (H = ∅ → E = E_iso) ∧
    (∀ u ∈ E \ E_iso,
      (fL u ∈ H ∧ fR u ∈ V ∧ fR u ∉ H ∧ deg (fR u) = 1) ∨
      (fR u ∈ H ∧ fL u ∈ V ∧ fL u ∉ H ∧ deg (fL u) = 1))
  have hmemL : ∀ u ∈ E, fL u ∈ V := fun u hu => Finset.mem_biUnion.mpr ⟨u, hu, by simp⟩
  have hmemR : ∀ u ∈ E, fR u ∈ V := fun u hu => Finset.mem_biUnion.mpr ⟨u, hu, by simp⟩
  have hdeg_pos : ∀ z ∈ V, 1 ≤ deg z := by
    intro z hz
    rcases Finset.mem_biUnion.mp hz with ⟨u, hu, hzu⟩
    simp only [Finset.mem_insert, Finset.mem_singleton] at hzu
    refine Finset.card_pos.mpr ⟨u, Finset.mem_filter.mpr ⟨hu, ?_⟩⟩
    rcases hzu with rfl | rfl <;> [exact Or.inl rfl; exact Or.inr rfl]
  have hEhub : ∀ u ∈ E \ E_iso,
      (fL u ∈ H ∧ fR u ∈ V \ H ∧ deg (fR u) = 1) ∨
      (fR u ∈ H ∧ fL u ∈ V \ H ∧ deg (fL u) = 1) := by
    intro u hu
    rcases Finset.mem_sdiff.mp hu with ⟨huE, hnotIso⟩
    have hLpos : 1 ≤ deg (fL u) := hdeg_pos (fL u) (hmemL u huE)
    have hRpos : 1 ≤ deg (fR u) := hdeg_pos (fR u) (hmemR u huE)
    by_cases hL2 : 2 ≤ deg (fL u)
    · have hRn2 : ¬ (2 ≤ deg (fR u)) := fun hR2 => hno_two_deg2 u huE ⟨hL2, hR2⟩
      have hR1 : deg (fR u) = 1 := by omega
      exact Or.inl ⟨Finset.mem_filter.mpr ⟨hmemL u huE, hL2⟩,
        Finset.mem_sdiff.mpr ⟨hmemR u huE, fun h => hRn2 (Finset.mem_filter.mp h).2⟩, hR1⟩
    · have hL1 : deg (fL u) = 1 := by omega
      have hR2 : 2 ≤ deg (fR u) := by
        by_contra hRn2; exact hnotIso (Finset.mem_filter.mpr ⟨huE, hL1, by omega⟩)
      exact Or.inr ⟨Finset.mem_filter.mpr ⟨hmemR u huE, hR2⟩,
        Finset.mem_sdiff.mpr ⟨hmemL u huE, fun h => hL2 (Finset.mem_filter.mp h).2⟩, hL1⟩
  have hsum_all : ∑ z ∈ V, deg z = 2 * E.card := by
    have hs : ∀ z ∈ V, deg z = ∑ u ∈ E, (if fL u = z ∨ fR u = z then 1 else 0) := fun z _ => Finset.card_filter _ _
    rw [Finset.sum_congr rfl hs, Finset.sum_comm]
    have hper : ∀ u ∈ E, (∑ z ∈ V, if fL u = z ∨ fR u = z then 1 else 0) = 2 := by
      intro u hu
      have hflt : V.filter (fun z => fL u = z ∨ fR u = z) = {fL u, fR u} := by
        ext z; simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
        constructor
        · rintro ⟨_, h | h⟩ <;> [exact Or.inl h.symm; exact Or.inr h.symm]
        · rintro (rfl | rfl) <;> [exact ⟨hmemL u hu, Or.inl rfl⟩; exact ⟨hmemR u hu, Or.inr rfl⟩]
      rw [← Finset.card_filter, hflt, Finset.card_pair (hneq u hu)]
    rw [Finset.sum_congr rfl hper, Finset.sum_const, smul_eq_mul, mul_comm]
  have hsum_H : ∑ z ∈ H, deg z = (E \ E_iso).card := by
    have hs : ∀ z ∈ H, deg z = ∑ u ∈ E, (if fL u = z ∨ fR u = z then 1 else 0) := fun z _ => Finset.card_filter _ _
    rw [Finset.sum_congr rfl hs, Finset.sum_comm]
    have hper : ∀ u ∈ E, (∑ z ∈ H, if fL u = z ∨ fR u = z then 1 else 0) = if u ∈ E \ E_iso then 1 else 0 := by
      intro u hu
      by_cases huH : u ∈ E \ E_iso
      · simp only [huH, ↓reduceIte]
        rcases hEhub u huH with ⟨hLH, hRnH, _⟩ | ⟨hRH, hLnH, _⟩
        · have hflt : H.filter (fun z => fL u = z ∨ fR u = z) = {fL u} := by
            ext z; simp only [Finset.mem_filter, Finset.mem_singleton]
            constructor
            · rintro ⟨hzH, h | h⟩
              · exact h.symm
              · exact absurd (h ▸ hzH) (Finset.mem_sdiff.mp hRnH).2
            · rintro rfl; exact ⟨hLH, Or.inl rfl⟩
          rw [← Finset.card_filter, hflt, Finset.card_singleton]
        · have hflt : H.filter (fun z => fL u = z ∨ fR u = z) = {fR u} := by
            ext z; simp only [Finset.mem_filter, Finset.mem_singleton]
            constructor
            · rintro ⟨hzH, h | h⟩
              · exact absurd (h ▸ hzH) (Finset.mem_sdiff.mp hLnH).2
              · exact h.symm
            · rintro rfl; exact ⟨hRH, Or.inr rfl⟩
          rw [← Finset.card_filter, hflt, Finset.card_singleton]
      · simp only [huH, ↓reduceIte]
        have huI : u ∈ E_iso := by by_contra hni; exact huH (Finset.mem_sdiff.mpr ⟨hu, hni⟩)
        obtain ⟨_, hL1, hR1⟩ := Finset.mem_filter.mp huI
        apply Finset.sum_eq_zero; intro z hzH
        have hz2 := (Finset.mem_filter.mp hzH).2
        simp only [ite_eq_right_iff, one_ne_zero, imp_false, not_or]
        exact ⟨fun h => by rw [h] at hL1; omega, fun h => by rw [h] at hR1; omega⟩
    rw [Finset.sum_congr rfl hper, ← Finset.card_filter]
    congr 1; ext u; simp only [Finset.mem_filter, Finset.mem_sdiff]
    exact ⟨fun ⟨h1, _, h2⟩ => ⟨h1, h2⟩, fun ⟨h1, h2⟩ => ⟨h1, h1, h2⟩⟩
  have hsum_leaf : ∑ z ∈ V \ H, deg z = (V \ H).card := by
    calc ∑ z ∈ V \ H, deg z = ∑ _z ∈ V \ H, 1 := Finset.sum_congr rfl fun z hz => by
          rcases Finset.mem_sdiff.mp hz with ⟨hzV, hznH⟩
          have h1 := hdeg_pos z hzV
          have h2 : ¬ (2 ≤ deg z) := fun h => hznH (Finset.mem_filter.mpr ⟨hzV, h⟩)
          omega
      _ = (V \ H).card := by simp
  have hH_sub : H ⊆ V := Finset.filter_subset _ _
  have hEiso_sub : E_iso ⊆ E := Finset.filter_subset _ _
  have hV_split : ∑ z ∈ V, deg z = (∑ z ∈ H, deg z) + (∑ z ∈ V \ H, deg z) := by
    rw [← Finset.sum_union Finset.disjoint_sdiff, Finset.union_sdiff_of_subset hH_sub]
  have hV_card : (V \ H).card + H.card = V.card := by
    rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hH_sub]; have := Finset.card_le_card hH_sub; omega
  have hE_card : (E \ E_iso).card + E_iso.card = E.card := by
    rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hEiso_sub]; have := Finset.card_le_card hEiso_sub; omega
  refine ⟨by omega, ?_, fun u hu => ?_⟩
  · intro hH0; apply Finset.Subset.antisymm _ hEiso_sub; intro u huE; by_contra hni
    rcases hEhub u (Finset.mem_sdiff.mpr ⟨huE, hni⟩) with ⟨hL, _, _⟩ | ⟨hR, _, _⟩
    · rw [hH0] at hL; exact Finset.notMem_empty _ hL
    · rw [hH0] at hR; exact Finset.notMem_empty _ hR
  · rcases hEhub u hu with ⟨hL, hRV, hdegR⟩ | ⟨hR, hLV, hdegL⟩
    · rcases Finset.mem_sdiff.mp hRV with ⟨h1, h2⟩; exact Or.inl ⟨hL, h1, h2, hdegR⟩
    · rcases Finset.mem_sdiff.mp hLV with ⟨h1, h2⟩; exact Or.inr ⟨hR, h1, h2, hdegL⟩

private theorem sum_coll_le_two_mul_p8 {α β : Type*} [DecidableEq α] [DecidableEq β]
    (S : Finset α) (coord : α → β) :
    (S.filter fun v => 2 ≤ (S.filter fun w => coord w = coord v).card).card ≤
      2 * (S.card - (S.image coord).card) := by
  let D : Finset β := S.image coord
  let S_coll : Finset α := S.filter fun v => 2 ≤ (S.filter fun w => coord w = coord v).card
  let fib : β → Finset α := fun a => S.filter fun w => coord w = a
  have hS_sum : S.card = ∑ a ∈ D, (fib a).card := by
    simpa [fib] using Finset.card_eq_sum_card_fiberwise (f := coord) (s := S) (t := D)
      (fun v hv => Finset.mem_image_of_mem coord hv)
  have hD_le : ∀ a ∈ D, 1 ≤ (fib a).card := fun a ha => by
    rcases Finset.mem_image.mp ha with ⟨v, hv, rfl⟩
    exact Finset.card_pos.mpr ⟨v, Finset.mem_filter.mpr ⟨hv, rfl⟩⟩
  have hR_sum : S.card - D.card = ∑ a ∈ D, ((fib a).card - 1) := by
    have h1 : (∑ a ∈ D, ((fib a).card - 1)) + D.card = ∑ a ∈ D, (fib a).card := by
      have : D.card = ∑ _a ∈ D, 1 := by simp
      rw [this, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun a ha => Nat.sub_add_cancel (hD_le a ha)
    omega
  have hcoll_sum : S_coll.card = ∑ a ∈ D, (S_coll.filter fun v => coord v = a).card :=
    Finset.card_eq_sum_card_fiberwise (f := coord) (s := S_coll) (t := D)
      (fun v hv => Finset.mem_image_of_mem coord (Finset.mem_filter.mp hv).1)
  rw [hcoll_sum, hR_sum, Finset.mul_sum]
  refine Finset.sum_le_sum fun a ha => ?_
  by_cases h2 : 2 ≤ (fib a).card
  · have hle : (S_coll.filter fun v => coord v = a).card ≤ (fib a).card :=
      Finset.card_le_card fun v hv => by
        rcases Finset.mem_filter.mp hv with ⟨hvC, hca⟩
        exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hvC).1, hca⟩
    omega
  · have h0 : (S_coll.filter fun v => coord v = a) = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]; intro v hv
      rcases Finset.mem_filter.mp hv with ⟨hvC, hca⟩
      have hge := (Finset.mem_filter.mp hvC).2; rw [hca] at hge; exact h2 hge
    rw [h0]; simp

private theorem subset_slack_le_p8 {α β : Type*} [DecidableEq α] [DecidableEq β]
    {A B : Finset α} (hAB : A ⊆ B) (f : α → β) :
    A.card - (A.image f).card ≤ B.card - (B.image f).card := by
  have hB : B = A ∪ (B \ A) := (Finset.union_sdiff_of_subset hAB).symm
  have hB_card : B.card = A.card + (B \ A).card := by
    conv_lhs => rw [hB]
    exact Finset.card_union_of_disjoint Finset.disjoint_sdiff
  have hImg_sub : B.image f ⊆ A.image f ∪ (B \ A).image f := by
    intro y hy; rcases Finset.mem_image.mp hy with ⟨x, hx, rfl⟩
    by_cases hxA : x ∈ A
    · exact Finset.mem_union_left _ (Finset.mem_image_of_mem f hxA)
    · exact Finset.mem_union_right _ (Finset.mem_image_of_mem f (Finset.mem_sdiff.mpr ⟨hx, hxA⟩))
  have hImg_le : (B.image f).card ≤ (A.image f).card + (B \ A).card := by
    calc (B.image f).card
        ≤ (A.image f ∪ (B \ A).image f).card := Finset.card_le_card hImg_sub
      _ ≤ (A.image f).card + ((B \ A).image f).card := Finset.card_union_le _ _
      _ ≤ (A.image f).card + (B \ A).card := Nat.add_le_add_left Finset.card_image_le _
  have hA_le : (A.image f).card ≤ A.card := Finset.card_image_le
  have hB_le : (B.image f).card ≤ B.card := Finset.card_image_le
  omega

private theorem sum_tri_superadd_p8 {α : Type*} [DecidableEq α] (D : Finset α) (r : α → ℕ) :
    ∑ a ∈ D, r a * (r a + 1) / 2 ≤ (∑ a ∈ D, r a) * ((∑ a ∈ D, r a) + 1) / 2 := by
  have hstep : ∀ x y : ℕ, x * (x + 1) / 2 + y * (y + 1) / 2 ≤ (x + y) * (x + y + 1) / 2 := by
    intro x y
    have h2 : ∀ z : ℕ, 2 ∣ z * (z + 1) := fun z => by
      rcases Nat.even_or_odd z with ⟨k, rfl⟩ | ⟨k, rfl⟩
      · exact ⟨k * (k + k + 1), by ring⟩
      · exact ⟨(2 * k + 1) * (k + 1), by ring⟩
    rcases h2 x with ⟨kx, hkx⟩; rcases h2 y with ⟨ky, hky⟩; rcases h2 (x + y) with ⟨kxy, hkxy⟩
    have h1 : x * (x + 1) / 2 = kx := by rw [hkx]; omega
    have h2' : y * (y + 1) / 2 = ky := by rw [hky]; omega
    have h3 : (x + y) * (x + y + 1) / 2 = kxy := by rw [hkxy]; omega
    have hmul : x * (x + 1) + y * (y + 1) ≤ (x + y) * (x + y + 1) := by nlinarith
    omega
  induction D using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha]
      exact le_trans (Nat.add_le_add_left ih _) (hstep (r a) (∑ b ∈ s, r b))

private theorem sum_halfsq_superadd_p8 {α : Type*} [DecidableEq α] (D : Finset α) (r : α → ℕ) :
    ∑ a ∈ D, ((r a + 1) / 2) * ((r a + 2) / 2) ≤
      ((∑ a ∈ D, r a) + 1) / 2 * (((∑ a ∈ D, r a) + 2) / 2) := by
  have hstep : ∀ x y : ℕ, ((x + 1) / 2) * ((x + 2) / 2) + ((y + 1) / 2) * ((y + 2) / 2) ≤
      ((x + y + 1) / 2) * ((x + y + 2) / 2) := by
    intro x y
    set qx := x / 2; set rx := x % 2
    set qy := y / 2; set ry := y % 2
    have hx : x = 2 * qx + rx := (Nat.div_add_mod x 2).symm
    have hy : y = 2 * qy + ry := (Nat.div_add_mod y 2).symm
    have hrx : rx = 0 ∨ rx = 1 := by omega
    have hry : ry = 0 ∨ ry = 1 := by omega
    rcases hrx with hrx0 | hrx1 <;> rcases hry with hry0 | hry1
    · rw [hx, hy, hrx0, hry0]
      rw [show (2 * qx + 0 + 1) / 2 = qx by omega, show (2 * qx + 0 + 2) / 2 = qx + 1 by omega,
          show (2 * qy + 0 + 1) / 2 = qy by omega, show (2 * qy + 0 + 2) / 2 = qy + 1 by omega,
          show (2 * qx + 0 + (2 * qy + 0) + 1) / 2 = qx + qy by omega,
          show (2 * qx + 0 + (2 * qy + 0) + 2) / 2 = qx + qy + 1 by omega]; nlinarith
    · rw [hx, hy, hrx0, hry1]
      rw [show (2 * qx + 0 + 1) / 2 = qx by omega, show (2 * qx + 0 + 2) / 2 = qx + 1 by omega,
          show (2 * qy + 1 + 1) / 2 = qy + 1 by omega, show (2 * qy + 1 + 2) / 2 = qy + 1 by omega,
          show (2 * qx + 0 + (2 * qy + 1) + 1) / 2 = qx + qy + 1 by omega,
          show (2 * qx + 0 + (2 * qy + 1) + 2) / 2 = qx + qy + 1 by omega]; nlinarith
    · rw [hx, hy, hrx1, hry0]
      rw [show (2 * qx + 1 + 1) / 2 = qx + 1 by omega, show (2 * qx + 1 + 2) / 2 = qx + 1 by omega,
          show (2 * qy + 0 + 1) / 2 = qy by omega, show (2 * qy + 0 + 2) / 2 = qy + 1 by omega,
          show (2 * qx + 1 + (2 * qy + 0) + 1) / 2 = qx + qy + 1 by omega,
          show (2 * qx + 1 + (2 * qy + 0) + 2) / 2 = qx + qy + 1 by omega]; nlinarith
    · rw [hx, hy, hrx1, hry1]
      rw [show (2 * qx + 1 + 1) / 2 = qx + 1 by omega, show (2 * qx + 1 + 2) / 2 = qx + 1 by omega,
          show (2 * qy + 1 + 1) / 2 = qy + 1 by omega, show (2 * qy + 1 + 2) / 2 = qy + 1 by omega,
          show (2 * qx + 1 + (2 * qy + 1) + 1) / 2 = qx + qy + 1 by omega,
          show (2 * qx + 1 + (2 * qy + 1) + 2) / 2 = qx + qy + 2 by omega]; nlinarith
  induction D using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha]
      exact le_trans (Nat.add_le_add_left ih _) (hstep (r a) (∑ b ∈ s, r b))

private theorem fin_lt_pairs_card_p8 {s : ℕ} (F : Finset (Fin s)) :
    ((F ×ˢ F).filter fun p => p.1 < p.2).card = F.card * (F.card - 1) / 2 := by
  let U := (F ×ˢ F).filter fun p => p.1 < p.2
  let L := (F ×ˢ F).filter fun p => p.2 < p.1
  have hdisj : Disjoint U L := Finset.disjoint_filter.mpr fun _ _ h1 h2 => lt_asymm h1 h2
  have hun : U ∪ L = F.offDiag := by
    ext ⟨a, b⟩
    simp only [U, L, Finset.mem_union, Finset.mem_filter, Finset.mem_product, Finset.mem_offDiag]
    constructor
    · rintro (⟨⟨ha, hb⟩, h⟩ | ⟨⟨ha, hb⟩, h⟩) <;> [exact ⟨ha, hb, ne_of_lt h⟩; exact ⟨ha, hb, ne_of_gt h⟩]
    · rintro ⟨ha, hb, hne⟩; rcases lt_or_gt_of_ne hne with h | h <;> [exact Or.inl ⟨⟨ha, hb⟩, h⟩; exact Or.inr ⟨⟨ha, hb⟩, h⟩]
  have hLeq : L = U.image Prod.swap := by
    ext ⟨a, b⟩
    simp only [U, L, Finset.mem_image, Finset.mem_filter, Finset.mem_product, Prod.exists, Prod.swap_prod_mk, Prod.mk.injEq]
    constructor
    · rintro ⟨⟨ha, hb⟩, h⟩; exact ⟨b, a, ⟨⟨hb, ha⟩, h⟩, rfl, rfl⟩
    · rintro ⟨c, d, ⟨⟨hc, hd⟩, h⟩, rfl, rfl⟩; exact ⟨⟨hd, hc⟩, h⟩
  have hLcard : L.card = U.card := by rw [hLeq, Finset.card_image_of_injective _ Prod.swap_injective]
  have hoff : U.card + L.card = F.offDiag.card := by rw [← Finset.card_union_of_disjoint hdisj, hun]
  rw [Finset.offDiag_card, hLcard] at hoff
  have hmul : F.card * F.card - F.card = F.card * (F.card - 1) := by
    cases h : F.card with | zero => simp | succ k => simp [Nat.mul_succ, Nat.succ_mul]
  rw [hmul] at hoff; change U.card = F.card * (F.card - 1) / 2; omega

private theorem sum_all_pairs_le_p8 {s : ℕ} (S : Finset (Fin s)) (coord : Fin s → Fin 513) :
    ((S ×ˢ S).filter fun p => p.1 < p.2 ∧ coord p.1 = coord p.2).card ≤
      (S.card - (S.image coord).card) * ((S.card - (S.image coord).card) + 1) / 2 := by
  let D : Finset (Fin 513) := S.image coord
  let fib : Fin 513 → Finset (Fin s) := fun a => S.filter fun v => coord v = a
  let P_all := (S ×ˢ S).filter fun p => p.1 < p.2 ∧ coord p.1 = coord p.2
  have hD_pos : ∀ a ∈ D, 1 ≤ (fib a).card := fun a ha => by
    rcases Finset.mem_image.mp ha with ⟨v, hv, rfl⟩; exact Finset.card_pos.mpr ⟨v, Finset.mem_filter.mpr ⟨hv, rfl⟩⟩
  have hR_sum : S.card - D.card = ∑ a ∈ D, ((fib a).card - 1) := by
    have hS_sum : S.card = ∑ a ∈ D, (fib a).card := by
      simpa [fib] using Finset.card_eq_sum_card_fiberwise (f := coord) (s := S) (t := D) (fun v hv => Finset.mem_image_of_mem coord hv)
    have h1 : (∑ a ∈ D, ((fib a).card - 1)) + D.card = ∑ a ∈ D, (fib a).card := by
      have : D.card = ∑ _a ∈ D, 1 := by simp
      rw [this, ← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun a ha => Nat.sub_add_cancel (hD_pos a ha)
    omega
  have hsub : P_all ⊆ D.biUnion fun a => (fib a ×ˢ fib a).filter fun p => p.1 < p.2 := by
    intro p hp; rcases Finset.mem_filter.mp hp with ⟨hprod, hlt, hceq⟩; rcases Finset.mem_product.mp hprod with ⟨h1, h2⟩
    refine Finset.mem_biUnion.mpr ⟨coord p.1, Finset.mem_image_of_mem coord h1, ?_⟩
    exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨h1, rfl⟩, Finset.mem_filter.mpr ⟨h2, hceq.symm⟩⟩, hlt⟩
  calc P_all.card
      ≤ (D.biUnion fun a => (fib a ×ˢ fib a).filter fun p => p.1 < p.2).card := Finset.card_le_card hsub
    _ ≤ ∑ a ∈ D, ((fib a ×ˢ fib a).filter fun p => p.1 < p.2).card := Finset.card_biUnion_le
    _ = ∑ a ∈ D, ((fib a).card - 1) * (((fib a).card - 1) + 1) / 2 := Finset.sum_congr rfl fun a ha => by
        rw [fin_lt_pairs_card_p8, Nat.sub_add_cancel (hD_pos a ha), mul_comm]
    _ ≤ (∑ a ∈ D, ((fib a).card - 1)) * ((∑ a ∈ D, ((fib a).card - 1)) + 1) / 2 := sum_tri_superadd_p8 D (fun a => (fib a).card - 1)
    _ = (S.card - D.card) * ((S.card - D.card) + 1) / 2 := by rw [← hR_sum]

private theorem sum_opp_pairs_le_p8 {s : ℕ} (S : Finset (Fin s)) (coord : Fin s → Fin 513) (pol : Fin s → Bool) :
    ((S ×ˢ S).filter fun p => p.1 < p.2 ∧ coord p.1 = coord p.2 ∧ pol p.1 ≠ pol p.2).card ≤
      ((S.card - (S.image coord).card) + 1) / 2 * (((S.card - (S.image coord).card) + 2) / 2) := by
  let D : Finset (Fin 513) := S.image coord
  let fib : Fin 513 → Finset (Fin s) := fun a => S.filter fun v => coord v = a
  let P_opp := (S ×ˢ S).filter fun p => p.1 < p.2 ∧ coord p.1 = coord p.2 ∧ pol p.1 ≠ pol p.2
  have hD_pos : ∀ a ∈ D, 1 ≤ (fib a).card := fun a ha => by
    rcases Finset.mem_image.mp ha with ⟨v, hv, rfl⟩; exact Finset.card_pos.mpr ⟨v, Finset.mem_filter.mpr ⟨hv, rfl⟩⟩
  have hR_sum : S.card - D.card = ∑ a ∈ D, ((fib a).card - 1) := by
    have hS_sum : S.card = ∑ a ∈ D, (fib a).card := by
      simpa [fib] using Finset.card_eq_sum_card_fiberwise (f := coord) (s := S) (t := D) (fun v hv => Finset.mem_image_of_mem coord hv)
    have h1 : (∑ a ∈ D, ((fib a).card - 1)) + D.card = ∑ a ∈ D, (fib a).card := by
      have : D.card = ∑ _a ∈ D, 1 := by simp
      rw [this, ← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun a ha => Nat.sub_add_cancel (hD_pos a ha)
    omega
  have hsub : P_opp ⊆ D.biUnion fun a => (fib a ×ˢ fib a).filter fun p => p.1 < p.2 ∧ pol p.1 ≠ pol p.2 := by
    intro p hp; rcases Finset.mem_filter.mp hp with ⟨hprod, hlt, hceq, hpol⟩; rcases Finset.mem_product.mp hprod with ⟨h1, h2⟩
    refine Finset.mem_biUnion.mpr ⟨coord p.1, Finset.mem_image_of_mem coord h1, ?_⟩
    exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨h1, rfl⟩, Finset.mem_filter.mpr ⟨h2, hceq.symm⟩⟩, hlt, hpol⟩
  have hfib_le : ∀ a ∈ D, ((fib a ×ˢ fib a).filter fun p => p.1 < p.2 ∧ pol p.1 ≠ pol p.2).card ≤
      (((fib a).card - 1) + 1) / 2 * ((((fib a).card - 1) + 2) / 2) := by
    intro a ha
    let F0 := (fib a).filter fun v => pol v = false
    let F1 := (fib a).filter fun v => pol v = true
    have hcard_le : ((fib a ×ˢ fib a).filter fun p => p.1 < p.2 ∧ pol p.1 ≠ pol p.2).card ≤ (F0 ×ˢ F1).card := by
      let g : Fin s × Fin s → Fin s × Fin s := fun p => if pol p.1 = false then p else (p.2, p.1)
      refine Finset.card_le_card_of_injOn g ?_ ?_
      · intro p hp; rcases Finset.mem_filter.mp (Finset.mem_coe.mp hp) with ⟨hprod, _, hpol⟩
        rcases Finset.mem_product.mp hprod with ⟨h1, h2⟩; apply Finset.mem_coe.mpr
        cases hp1 : pol p.1 <;> cases hp2 : pol p.2
        · exact absurd (hp1.trans hp2.symm) hpol
        · simp [g, hp1, F0, F1, h1, h2, hp2]
        · simp [g, hp1, F0, F1, h1, h2, hp2]
        · exact absurd (hp1.trans hp2.symm) hpol
      · intro p₁ hp₁ p₂ hp₂ heq
        rcases Finset.mem_filter.mp (Finset.mem_coe.mp hp₁) with ⟨_, hlt₁, hpol₁⟩
        rcases Finset.mem_filter.mp (Finset.mem_coe.mp hp₂) with ⟨_, hlt₂, hpol₂⟩
        cases h1 : pol p₁.1 <;> cases h2 : pol p₂.1 <;> simp only [g, h1, h2, Bool.true_eq_false, ↓reduceIte] at heq
        · exact heq
        · exfalso; have ha' := congrArg Prod.fst heq; have hb' := congrArg Prod.snd heq; dsimp at ha' hb'
          rw [ha', hb'] at hlt₁; exact lt_asymm hlt₁ hlt₂
        · exfalso; have ha' := congrArg Prod.fst heq; have hb' := congrArg Prod.snd heq; dsimp at ha' hb'
          rw [← ha', ← hb'] at hlt₂; exact lt_asymm hlt₁ hlt₂
        · exact Prod.ext (congrArg Prod.snd heq) (congrArg Prod.fst heq)
    have hsumF : F0.card + F1.card = (fib a).card := by
      have hd : Disjoint F0 F1 := Finset.disjoint_filter.mpr fun _ _ h0 h1 => by rw [h0] at h1; cases h1
      have hu : F0 ∪ F1 = fib a := by ext v; simp only [F0, F1, Finset.mem_union, Finset.mem_filter]; cases pol v <;> simp
      rw [← Finset.card_union_of_disjoint hd, hu]
    have hm := hD_pos a ha
    rw [Finset.card_product] at hcard_le
    have hprod_le : F0.card * F1.card ≤ ((fib a).card / 2) * (((fib a).card + 1) / 2) := by
      set m := (fib a).card; set q := m / 2; set r := m % 2
      have hm_eq : m = 2 * q + r := (Nat.div_add_mod m 2).symm
      have hr : r = 0 ∨ r = 1 := by omega
      rcases hr with hr0 | hr1
      · have hq1 : (m + 1) / 2 = q := by omega
        have hsum2z : (F0.card : ℤ) + (F1.card : ℤ) = 2 * (q : ℤ) := by omega
        rw [hq1]
        have hdiff : (F0.card : ℤ) * F1.card ≤ (q : ℤ) * q := by
          nlinarith [sq_nonneg ((F0.card : ℤ) - (q : ℤ))]
        exact_mod_cast hdiff
      · have hq1 : (m + 1) / 2 = q + 1 := by omega
        have hsum2 : F0.card + F1.card = 2 * q + 1 := by omega
        rw [hq1]
        have hdiff : (F0.card : ℤ) * F1.card ≤ (q : ℤ) * (q + 1) := by
          by_cases hle : F0.card ≤ q
          · nlinarith
          · have : (q : ℤ) + 1 ≤ F0.card := by omega
            nlinarith
        exact_mod_cast hdiff
    have hsub1 : (fib a).card - 1 + 1 = (fib a).card := Nat.sub_add_cancel hm
    have hsub2 : (fib a).card - 1 + 2 = (fib a).card + 1 := by omega
    rw [hsub1, hsub2]; exact le_trans hcard_le hprod_le
  calc P_opp.card
      ≤ (D.biUnion fun a => (fib a ×ˢ fib a).filter fun p => p.1 < p.2 ∧ pol p.1 ≠ pol p.2).card := Finset.card_le_card hsub
    _ ≤ ∑ a ∈ D, ((fib a ×ˢ fib a).filter fun p => p.1 < p.2 ∧ pol p.1 ≠ pol p.2).card := Finset.card_biUnion_le
    _ ≤ ∑ a ∈ D, (((fib a).card - 1) + 1) / 2 * ((((fib a).card - 1) + 2) / 2) := Finset.sum_le_sum hfib_le
    _ ≤ ((∑ a ∈ D, ((fib a).card - 1)) + 1) / 2 * (((∑ a ∈ D, ((fib a).card - 1)) + 2) / 2) := sum_halfsq_superadd_p8 D (fun a => (fib a).card - 1)
    _ = ((S.card - D.card) + 1) / 2 * (((S.card - D.card) + 2) / 2) := by rw [← hR_sum]

/-! ### S3. Shared Gate-Level Structural Primitives -/

private theorem i1a_struct_p8 {s : ℕ} (P : B2Program 513 s)
    (hnorm : ∀ u : Fin s, (P.lines u).left ≠ (P.lines u).right ∧ isEssentialB2Op (P.lines u).op = true)
    (hno0 : ∀ u : Fin s,
      (∀ a, (P.lines u).left = .input a → 1 ≤ a.val) ∧
      (∀ a, (P.lines u).right = .input a → 1 ≤ a.val))
    {v : Fin s} (hcard1 : (gateDirectInputsP6 P v).card = 1) (hand : isAndTypeB2Op (P.lines v).op = true) :
    ∃ (a : Fin 513) (w : Fin s) (cIn cG maj : Bool),
      1 ≤ a.val ∧ w.val < v.val ∧ gateDirectInputsP6 P v = {a} ∧
      ((P.lines v).left = .input a ∧ (P.lines v).right = .gate w ∨
       (P.lines v).left = .gate w ∧ (P.lines v).right = .input a) ∧
      (∀ xb : Fin 513 → Bool,
        P.trace xb (.gate v) = !maj ↔ (xb a = !cIn ∧ P.trace xb (.gate w) = !cG)) := by
  obtain ⟨cL, cR, maj, hmin⟩ := andType_unique_minority_p6 hand
  cases hl : (P.lines v).left with
  | input a =>
      cases hr : (P.lines v).right with
      | input b =>
          exfalso; have hab : a ≠ b := fun h => (hnorm v).1 (by rw [hl, hr, h])
          have hc2 : (gateDirectInputsP6 P v).card = 2 := by unfold gateDirectInputsP6; rw [hl, hr]; exact Finset.card_pair hab
          omega
      | gate w =>
          have hlt := P.lines_right_lt v; rw [hr] at hlt
          refine ⟨a, w, cL, cR, maj, (hno0 v).1 a hl, hlt, by unfold gateDirectInputsP6; rw [hl, hr]; simp, Or.inl ⟨rfl, rfl⟩, fun xb => ?_⟩
          rw [B2Program.trace_gate, P.eval_eq_lines, hl, hr, B2Program.trace_input]; exact hmin _ _
  | gate w =>
      cases hr : (P.lines v).right with
      | gate _ =>
          exfalso
          have hc0 : (gateDirectInputsP6 P v).card = 0 := by unfold gateDirectInputsP6; rw [hl, hr]; simp
          omega
      | input a =>
          have hlt := P.lines_left_lt v; rw [hl] at hlt
          refine ⟨a, w, cR, cL, maj, (hno0 v).2 a hr, hlt, by unfold gateDirectInputsP6; rw [hl, hr]; simp, Or.inr ⟨rfl, rfl⟩, fun xb => ?_⟩
          rw [B2Program.trace_gate, P.eval_eq_lines, hl, hr, B2Program.trace_input]; exact (hmin _ _).trans and_comm

private theorem i1a_ctrl_from_spec_p8 {s : ℕ} {P : B2Program 513 s} {v w : Fin s} {a : Fin 513}
    {cIn cG maj : Bool}
    (hspec : ∀ xb : Fin 513 → Bool, P.trace xb (.gate v) = !maj ↔ (xb a = !cIn ∧ P.trace xb (.gate w) = !cG)) :
    (∀ xb, xb a = cIn → P.trace xb (.gate v) = maj) ∧
    (∀ xb, P.trace xb (.gate w) = cG → P.trace xb (.gate v) = maj) := by
  refine ⟨fun xb hxa => ?_, fun xb hwg => ?_⟩
  · by_contra hne
    have h1 := ((hspec xb).mp (bool_not_eq_of_ne_p8 (Ne.symm hne)).symm).1; rw [hxa] at h1; cases cIn <;> cases h1
  · by_contra hne
    have h2 := ((hspec xb).mp (bool_not_eq_of_ne_p8 (Ne.symm hne)).symm).2; rw [hwg] at h2; cases cG <;> cases h2

private theorem i0_ctrl_p8 {s : ℕ} {P : B2Program 513 s} {z y₁ y₂ : Fin s} {c₁ c₂ maj : Bool}
    (hsp : ∀ xb : Fin 513 → Bool, P.trace xb (.gate z) = !maj ↔ (P.trace xb (.gate y₁) = !c₁ ∧ P.trace xb (.gate y₂) = !c₂)) :
    (∀ xb, P.trace xb (.gate y₁) = c₁ → P.trace xb (.gate z) = maj) ∧
    (∀ xb, P.trace xb (.gate y₂) = c₂ → P.trace xb (.gate z) = maj) := by
  refine ⟨fun xb h1 => ?_, fun xb h2 => ?_⟩
  · by_contra hne; have ha := ((hsp xb).mp (bool_not_eq_of_ne_p8 (Ne.symm hne)).symm).1; rw [h1] at ha; cases c₁ <;> cases ha
  · by_contra hne; have hb := ((hsp xb).mp (bool_not_eq_of_ne_p8 (Ne.symm hne)).symm).2; rw [h2] at hb; cases c₂ <;> cases hb

private theorem aout_child_ctrl_p8 {s : ℕ}
    (Cmat : B2Circuit 513 256) (P : B2Program 513 s) (neg : Fin 256 → Bool) (gOut : Fin 256 → Fin s)
    (htrace_out : ∀ (x : ZMod Secp256k1.n), x ≠ 0 → ∀ j : Fin 256,
      P.trace (encodeSecpPoint (x • Secp256k1.gen)) (.gate (gOut j)) =
        xor (neg j) (Cmat.eval (encodeSecpPoint (x • Secp256k1.gen)) j))
    {j : Fin 256} (hand : isAndTypeB2Op (P.lines (gOut j)).op = true)
    {vL vR : Fin s} (hL : (P.lines (gOut j)).left = .gate vL) (hR : (P.lines (gOut j)).right = .gate vR) :
    ∃ cL cR majOut : Bool, ∀ x : ZMod Secp256k1.n, x ≠ 0 →
      (Cmat.eval (encodeSecpPoint (x • Secp256k1.gen)) j = !majOut ↔
        (P.trace (encodeSecpPoint (x • Secp256k1.gen)) (.gate vL) = !cL ∧
         P.trace (encodeSecpPoint (x • Secp256k1.gen)) (.gate vR) = !cR)) ∧
      (P.trace (encodeSecpPoint (x • Secp256k1.gen)) (.gate vL) = cL →
        Cmat.eval (encodeSecpPoint (x • Secp256k1.gen)) j = majOut) ∧
      (P.trace (encodeSecpPoint (x • Secp256k1.gen)) (.gate vR) = cR →
        Cmat.eval (encodeSecpPoint (x • Secp256k1.gen)) j = majOut) := by
  obtain ⟨cL, cR, maj, hmin⟩ := andType_unique_minority_p6 hand
  refine ⟨cL, cR, xor (neg j) maj, fun x hx => ?_⟩
  have htr := htrace_out x hx j; rw [B2Program.trace_gate, P.eval_eq_lines, hL, hR] at htr
  refine ⟨⟨fun hm => (hmin _ _).mp (by rw [htr, hm]; cases neg j <;> cases maj <;> rfl),
    fun hp => by have hop := (hmin _ _).mpr hp; rw [hop] at htr; cases h1 : neg j <;> cases h2 : maj <;> cases h3 : Cmat.eval (encodeSecpPoint (x • Secp256k1.gen)) j <;> simp [h1, h2, h3] at htr ⊢⟩,
    fun hvL => by rw [hvL, andType_ctrl_left_p6 hmin] at htr; exact (bool_xor_eq_iff (neg j) _ maj).mp htr.symm,
    fun hvR => by rw [hvR, andType_ctrl_right_p6 hmin] at htr; exact (bool_xor_eq_iff (neg j) _ maj).mp htr.symm⟩

private theorem b2_exact_output_direct_p8 {s : ℕ}
    (Cmat : B2Circuit 513 256) (hCmat : SolvesSecpExactB2 Cmat)
    (P : B2Program 513 s) (neg : Fin 256 → Bool) (gOut : Fin 256 → Fin s)
    (hno0 : ∀ u : Fin s,
      (∀ a, (P.lines u).left = .input a → 1 ≤ a.val) ∧
      (∀ a, (P.lines u).right = .input a → 1 ≤ a.val))
    (htrace_out : ∀ (x : ZMod Secp256k1.n), x ≠ 0 → ∀ j : Fin 256,
      P.trace (encodeSecpPoint (x • Secp256k1.gen)) (.gate (gOut j)) =
        xor (neg j) (Cmat.eval (encodeSecpPoint (x • Secp256k1.gen)) j)) :
    (∀ j : Fin 256, isAndTypeB2Op (P.lines (gOut j)).op = true →
      ∀ a : Fin 513, (P.lines (gOut j)).left ≠ .input a ∧ (P.lines (gOut j)).right ≠ .input a) ∧
    (∀ u ∈ ((Finset.univ.image gOut).filter fun u =>
        isLinearB2Op (P.lines u).op = true ∧ (gateDirectInputsP6 P u).card ≠ 0),
      ∃ (j : Fin 256) (v : Fin s) (a : Fin 513) (c : Bool),
        u = gOut j ∧ 1 ≤ a.val ∧
        ((P.lines u).left = .gate v ∧ (P.lines u).right = .input a ∨
         (P.lines u).left = .input a ∧ (P.lines u).right = .gate v) ∧
        ∀ x : ZMod Secp256k1.n, x ≠ 0 →
          Cmat.eval (encodeSecpPoint (x • Secp256k1.gen)) j =
            xor c (xor (P.trace (encodeSecpPoint (x • Secp256k1.gen)) (.gate v))
                       (encodeSecpPoint (x • Secp256k1.gen) a))) := by
  have hAnd_no_in : ∀ j : Fin 256, isAndTypeB2Op (P.lines (gOut j)).op = true →
      ∀ a : Fin 513, (P.lines (gOut j)).left ≠ .input a ∧ (P.lines (gOut j)).right ≠ .input a := by
    intro j hand a; obtain ⟨cL, cR, maj, hmin⟩ := andType_unique_minority_p6 hand
    constructor
    · intro hl; apply single_coord_cannot_force_output_p8 Cmat hCmat j a ((hno0 (gOut j)).1 a hl) cL (xor (neg j) maj)
      intro x hx hxa; have htr := htrace_out x hx j
      rw [B2Program.trace_gate, P.eval_eq_lines, hl, B2Program.trace_input, hxa, andType_ctrl_left_p6 hmin] at htr
      exact (bool_xor_eq_iff (neg j) _ maj).mp htr.symm
    · intro hr; apply single_coord_cannot_force_output_p8 Cmat hCmat j a ((hno0 (gOut j)).2 a hr) cR (xor (neg j) maj)
      intro x hx hxa; have htr := htrace_out x hx j
      rw [B2Program.trace_gate, P.eval_eq_lines, hr, B2Program.trace_input, hxa, andType_ctrl_right_p6 hmin] at htr
      exact (bool_xor_eq_iff (neg j) _ maj).mp htr.symm
  have hLin_not_both_in : ∀ j : Fin 256, isLinearB2Op (P.lines (gOut j)).op = true →
      ∀ a b : Fin 513, (P.lines (gOut j)).left = .input a → (P.lines (gOut j)).right = .input b → False := by
    intro j hlin a b hl hr; obtain ⟨c₀, hc₀⟩ := linear_eq_xor_const hlin
    apply secp256k1_exact_b2_no_affine_output Cmat hCmat j (b2z (xor (neg j) c₀))
      (fun i => (if i = a then 1 else 0) + (if i = b then 1 else 0))
    intro x hx; have htr := htrace_out x hx j
    rw [B2Program.trace_gate, P.eval_eq_lines, hl, hr, B2Program.trace_input, B2Program.trace_input, hc₀] at htr
    rw [(bool_xor_eq_iff (neg j) _ _).mp htr.symm]
    have hbx : ∀ p q : Bool, b2z (xor p q) = b2z p + b2z q := fun p q => by cases p <;> cases q <;> decide
    simp only [add_mul, Finset.sum_add_distrib, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, hbx]; ring
  refine ⟨hAnd_no_in, fun u hu => ?_⟩
  rcases Finset.mem_filter.mp hu with ⟨huO, hlin, hne0⟩; rcases Finset.mem_image.mp huO with ⟨j, _, rfl⟩
  obtain ⟨c0, hc0⟩ := linear_eq_xor_const hlin
  cases hl : (P.lines (gOut j)).left with
  | gate v =>
      cases hr : (P.lines (gOut j)).right with
      | gate _ => exfalso; apply hne0; simp [gateDirectInputsP6, hl, hr]
      | input a =>
          refine ⟨j, v, a, xor (neg j) c0, rfl, (hno0 (gOut j)).2 a hr, Or.inl ⟨rfl, rfl⟩, fun x hx => ?_⟩
          have htr := htrace_out x hx j; rw [B2Program.trace_gate, P.eval_eq_lines, hl, hr, B2Program.trace_input, hc0] at htr
          rw [(bool_xor_eq_iff (neg j) _ _).mp htr.symm]
          cases neg j <;> cases c0 <;> cases P.trace (encodeSecpPoint (x • Secp256k1.gen)) (.gate v) <;> cases encodeSecpPoint (x • Secp256k1.gen) a <;> rfl
  | input a =>
      cases hr : (P.lines (gOut j)).right with
      | input b => exact absurd hr (hLin_not_both_in j hlin a b hl)
      | gate v =>
          refine ⟨j, v, a, xor (neg j) c0, rfl, (hno0 (gOut j)).1 a hl, Or.inr ⟨rfl, rfl⟩, fun x hx => ?_⟩
          have htr := htrace_out x hx j; rw [B2Program.trace_gate, P.eval_eq_lines, hl, hr, B2Program.trace_input, hc0] at htr
          rw [(bool_xor_eq_iff (neg j) _ _).mp htr.symm]
          cases neg j <;> cases c0 <;> cases P.trace (encodeSecpPoint (x • Secp256k1.gen)) (.gate v) <;> cases encodeSecpPoint (x • Secp256k1.gen) a <;> rfl

private theorem b2_exact_lmix_child_p8 {s : ℕ}
    (Cmat : B2Circuit 513 256) (hCmat : SolvesSecpExactB2 Cmat)
    (P : B2Program 513 s) (neg : Fin 256 → Bool) (gOut : Fin 256 → Fin s)
    (hnorm : ∀ u : Fin s, (P.lines u).left ≠ (P.lines u).right ∧ isEssentialB2Op (P.lines u).op = true)
    (hno0 : ∀ u : Fin s,
      (∀ a, (P.lines u).left = .input a → 1 ≤ a.val) ∧
      (∀ a, (P.lines u).right = .input a → 1 ≤ a.val))
    (htrace_out : ∀ (x : ZMod Secp256k1.n), x ≠ 0 → ∀ j : Fin 256,
      P.trace (encodeSecpPoint (x • Secp256k1.gen)) (.gate (gOut j)) =
        xor (neg j) (Cmat.eval (encodeSecpPoint (x • Secp256k1.gen)) j))
    (lmixChild : Fin s → Fin s)
    (hlmix_def : lmixChild = fun u => match (P.lines u).left, (P.lines u).right with | .gate v, .input _ => v | .input _, .gate v => v | _, _ => u)
    (L_mix : Finset (Fin s))
    (hLmix_struct : ∀ u ∈ L_mix, ∃ (j : Fin 256) (v : Fin s) (a : Fin 513) (c : Bool),
      u = gOut j ∧ 1 ≤ a.val ∧
      ((P.lines u).left = .gate v ∧ (P.lines u).right = .input a ∨
       (P.lines u).left = .input a ∧ (P.lines u).right = .gate v) ∧
      ∀ x : ZMod Secp256k1.n, x ≠ 0 →
        Cmat.eval (encodeSecpPoint (x • Secp256k1.gen)) j =
          xor c (xor (P.trace (encodeSecpPoint (x • Secp256k1.gen)) (.gate v)) (encodeSecpPoint (x • Secp256k1.gen) a))) :
    (∀ u ∈ L_mix, lmixChild u ∈
      ((Finset.univ \ Finset.univ.image gOut).filter fun v => (gateDirectInputsP6 P v).card = 1 ∧ isLinearB2Op (P.lines v).op = true) ∪
      ((Finset.univ \ Finset.univ.image gOut).filter fun v => (gateDirectInputsP6 P v).card = 0)) ∧
    Set.InjOn lmixChild L_mix := by
  let O : Finset (Fin s) := Finset.univ.image gOut
  let I : Finset (Fin s) := Finset.univ \ O
  constructor
  · intro u hu; obtain ⟨j, v, a, c, rfl, ha1, hlr, hev⟩ := hLmix_struct u hu
    have hlc : lmixChild (gOut j) = v := by rw [hlmix_def]; rcases hlr with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> simp [h1, h2]
    rw [hlc]
    have hv_I : v ∈ I := by
      rw [Finset.mem_sdiff]; refine ⟨Finset.mem_univ _, fun hvO => ?_⟩
      rcases Finset.mem_image.mp hvO with ⟨j', _, hv_eq⟩
      have hne_jj : j ≠ j' := by
        rintro rfl; rcases hlr with ⟨hl, _⟩ | ⟨_, hr⟩
        · have hlt := P.lines_left_lt (gOut j); rw [hl, ← hv_eq] at hlt; exact lt_irrefl _ hlt
        · have hlt := P.lines_right_lt (gOut j); rw [hr, ← hv_eq] at hlt; exact lt_irrefl _ hlt
      apply out_coord_cannot_force_output_p8 Cmat hCmat j j' hne_jj a ha1 false false (xor c (xor (xor (neg j') false) false))
      intro x hx hj' hxa; have he1 := hev x hx; have he2 := htrace_out x hx j'; rw [hv_eq, hj'] at he2; rw [he2, hxa] at he1; exact he1
    have hforb := secp256k1_exact_b2_lmix_child_forbidden Cmat hCmat P v j a ha1 c hev
    have hv_not_2 : (gateDirectInputsP6 P v).card ≠ 2 := by
      intro h2; cases hl : (P.lines v).left with
      | gate _ =>
          have : (gateDirectInputsP6 P v).card ≤ 1 := by unfold gateDirectInputsP6; rw [hl]; cases (P.lines v).right <;> simp
          omega
      | input b => cases hr : (P.lines v).right with
        | gate _ =>
            have : (gateDirectInputsP6 P v).card ≤ 1 := by unfold gateDirectInputsP6; rw [hl, hr]; simp
            omega
        | input d => exact hforb.1 b d ((hno0 v).1 b hl) ((hno0 v).2 d hr) (fun h => (hnorm v).1 (by rw [hl, hr, h])) (hnorm v).2 hl hr
    have hv_not_1A : ¬ ((gateDirectInputsP6 P v).card = 1 ∧ isAndTypeB2Op (P.lines v).op = true) := by
      rintro ⟨h1, hand⟩; cases hl : (P.lines v).left with
      | input b => exact hforb.2 hand b ((hno0 v).1 b hl) (Or.inl hl)
      | gate _ => cases hr : (P.lines v).right with
        | input b => exact hforb.2 hand b ((hno0 v).2 b hr) (Or.inr hr)
        | gate _ =>
            have : (gateDirectInputsP6 P v).card = 0 := by unfold gateDirectInputsP6; rw [hl, hr]; simp
            omega
    have hle := gateDirectInputsP6_card_le_two_p8 P v
    by_cases hc0 : (gateDirectInputsP6 P v).card = 0
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hv_I, hc0⟩)
    · have hc1 : (gateDirectInputsP6 P v).card = 1 := by omega
      rcases (isEssentialB2Op_iff_linear_or_andType _).mp (hnorm v).2 with hlin | hand
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hv_I, hc1, hlin⟩)
      · exact absurd ⟨hc1, hand⟩ hv_not_1A
  · intro u₁ hu₁ u₂ hu₂ heq; by_contra hne_u
    obtain ⟨j₁, v₁, a₁, c₁, rfl, _, hlr₁, hev₁⟩ := hLmix_struct u₁ hu₁
    obtain ⟨j₂, v₂, a₂, c₂, rfl, _, hlr₂, hev₂⟩ := hLmix_struct u₂ hu₂
    have hv_eq : v₁ = v₂ := by
      have h1 : lmixChild (gOut j₁) = v₁ := by rw [hlmix_def]; rcases hlr₁ with ⟨p, q⟩ | ⟨p, q⟩ <;> simp [p, q]
      have h2 : lmixChild (gOut j₂) = v₂ := by rw [hlmix_def]; rcases hlr₂ with ⟨p, q⟩ | ⟨p, q⟩ <;> simp [p, q]
      rw [← h1, ← h2]; exact heq
    subst hv_eq
    have hjne : j₁ ≠ j₂ := fun h => hne_u (congrArg gOut h)
    apply secp256k1_exact_b2_no_pair_xor_affine Cmat hCmat j₁ j₂ hjne (b2z (xor c₁ c₂))
      (fun i => (if i = a₁ then 1 else 0) + (if i = a₂ then 1 else 0))
    intro x hx
    have hbx : ∀ p q : Bool, b2z (xor p q) = b2z p + b2z q := fun p q => by cases p <;> cases q <;> decide
    have h1 := hev₁ x hx; have h2 := hev₂ x hx
    rw [h1, h2]
    have hlhs : b2z (xor (xor c₁ (xor (P.trace (encodeSecpPoint (x • Secp256k1.gen)) (.gate v₁)) (encodeSecpPoint (x • Secp256k1.gen) a₁)))
                         (xor c₂ (xor (P.trace (encodeSecpPoint (x • Secp256k1.gen)) (.gate v₁)) (encodeSecpPoint (x • Secp256k1.gen) a₂)))) =
        b2z (xor c₁ c₂) + b2z (encodeSecpPoint (x • Secp256k1.gen) a₁) + b2z (encodeSecpPoint (x • Secp256k1.gen) a₂) := by
      generalize P.trace (encodeSecpPoint (x • Secp256k1.gen)) (.gate v₁) = tv
      generalize encodeSecpPoint (x • Secp256k1.gen) a₁ = xa1
      generalize encodeSecpPoint (x • Secp256k1.gen) a₂ = xa2
      cases c₁ <;> cases c₂ <;> cases tv <;> cases xa1 <;> cases xa2 <;> decide
    rw [hlhs]
    simp only [add_mul, Finset.sum_add_distrib, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]; ring

private theorem b2_exact_aout_child_spec_p8 {s : ℕ}
    (Cmat : B2Circuit 513 256) (hCmat : SolvesSecpExactB2 Cmat)
    (P : B2Program 513 s) (neg : Fin 256 → Bool) (gOut : Fin 256 → Fin s)
    (hnorm : ∀ u : Fin s, (P.lines u).left ≠ (P.lines u).right ∧ isEssentialB2Op (P.lines u).op = true)
    (hno0 : ∀ u : Fin s,
      (∀ a, (P.lines u).left = .input a → 1 ≤ a.val) ∧
      (∀ a, (P.lines u).right = .input a → 1 ≤ a.val))
    (htrace_out : ∀ (x : ZMod Secp256k1.n), x ≠ 0 → ∀ j : Fin 256,
      P.trace (encodeSecpPoint (x • Secp256k1.gen)) (.gate (gOut j)) =
        xor (neg j) (Cmat.eval (encodeSecpPoint (x • Secp256k1.gen)) j))
    (leftChild rightChild lmixChild : Fin s → Fin s)
    (hlmix_def : lmixChild = fun u => match (P.lines u).left, (P.lines u).right with | .gate v, .input _ => v | .input _, .gate v => v | _, _ => u)
    (A_out L_mix I_1A I_non1A F_L : Finset (Fin s))
    (hAout_def : A_out = (Finset.univ.image gOut).filter fun u => isAndTypeB2Op (P.lines u).op = true)
    (hLmix_def : L_mix = (Finset.univ.image gOut).filter fun u => isLinearB2Op (P.lines u).op = true ∧ (gateDirectInputsP6 P u).card ≠ 0)
    (hI1A_def : I_1A = (Finset.univ \ Finset.univ.image gOut).filter fun v => (gateDirectInputsP6 P v).card = 1 ∧ isAndTypeB2Op (P.lines v).op = true)
    (hInon1A_def : I_non1A =
      ((Finset.univ \ Finset.univ.image gOut).filter fun v => (gateDirectInputsP6 P v).card = 1 ∧ isLinearB2Op (P.lines v).op = true) ∪
      ((Finset.univ \ Finset.univ.image gOut).filter fun v => (gateDirectInputsP6 P v).card = 0))
    (hFL_def : F_L = L_mix.image lmixChild)
    (hLmix_struct : ∀ u ∈ L_mix, ∃ (j : Fin 256) (v : Fin s) (a : Fin 513) (c : Bool),
      u = gOut j ∧ 1 ≤ a.val ∧
      ((P.lines u).left = .gate v ∧ (P.lines u).right = .input a ∨
       (P.lines u).left = .input a ∧ (P.lines u).right = .gate v) ∧
      ∀ x : ZMod Secp256k1.n, x ≠ 0 →
        Cmat.eval (encodeSecpPoint (x • Secp256k1.gen)) j =
          xor c (xor (P.trace (encodeSecpPoint (x • Secp256k1.gen)) (.gate v)) (encodeSecpPoint (x • Secp256k1.gen) a)))
    (hAout_children_gates : ∀ u ∈ A_out, (P.lines u).left = .gate (leftChild u) ∧ (P.lines u).right = .gate (rightChild u) ∧ leftChild u ≠ rightChild u) :
    ∀ u ∈ A_out, ∀ z : Fin s, (leftChild u = z ∨ rightChild u = z) → z ∈ I_1A ∨ z ∈ I_non1A \ F_L := by
  subst hAout_def; subst hLmix_def; subst hI1A_def; subst hInon1A_def; subst hFL_def
  let O : Finset (Fin s) := Finset.univ.image gOut; let I : Finset (Fin s) := Finset.univ \ O
  let L_mix : Finset (Fin s) := O.filter fun u => isLinearB2Op (P.lines u).op = true ∧ (gateDirectInputsP6 P u).card ≠ 0
  let F_L : Finset (Fin s) := L_mix.image lmixChild
  intro u hu z hz; rcases Finset.mem_filter.mp hu with ⟨huO, hand⟩; rcases Finset.mem_image.mp huO with ⟨j, _, rfl⟩
  obtain ⟨hL_eq, hR_eq, _⟩ := hAout_children_gates (gOut j) hu
  obtain ⟨cL, cR, majOut, hsp⟩ := aout_child_ctrl_p8 Cmat P neg gOut htrace_out hand hL_eq hR_eq
  have hcz : ∃ cz : Bool, ∀ x : ZMod Secp256k1.n, x ≠ 0 →
      (P.trace (encodeSecpPoint (x • Secp256k1.gen)) (.gate z) = cz → Cmat.eval (encodeSecpPoint (x • Secp256k1.gen)) j = majOut) ∧
      (Cmat.eval (encodeSecpPoint (x • Secp256k1.gen)) j = !majOut → P.trace (encodeSecpPoint (x • Secp256k1.gen)) (.gate z) = !cz) := by
    rcases hz with hLz | hRz
    · exact ⟨cL, fun x hx => ⟨fun h => (hsp x hx).2.1 (by rwa [hLz]), fun hm => by rw [← hLz]; exact ((hsp x hx).1.mp hm).1⟩⟩
    · exact ⟨cR, fun x hx => ⟨fun h => (hsp x hx).2.2 (by rwa [hRz]), fun hm => by rw [← hRz]; exact ((hsp x hx).1.mp hm).2⟩⟩
  obtain ⟨cz, hcz⟩ := hcz
  have hz_I : z ∈ I := by
    rw [Finset.mem_sdiff]; refine ⟨Finset.mem_univ _, fun hzO => ?_⟩
    rcases Finset.mem_image.mp hzO with ⟨j', _, hz_eq⟩
    have hne_jj : j' ≠ j := by
      rintro rfl; rcases hz with hLz | hRz
      · have hlt := P.lines_left_lt (gOut j'); rw [hL_eq, hLz, ← hz_eq] at hlt; exact lt_irrefl _ hlt
      · have hlt := P.lines_right_lt (gOut j'); rw [hR_eq, hRz, ← hz_eq] at hlt; exact lt_irrefl _ hlt
    obtain ⟨k, hlo, hhi, hk1, hk2⟩ := all4_output_pair_p8 j' j hne_jj (xor (neg j') cz) (!majOut)
    have hne0 := zmod_ne_zero_of_unique_range_p8 hlo hhi
    have htr' := htrace_out _ hne0 j'; rw [hz_eq, exact_b2_eval_at_unique_p8 Cmat hCmat hlo hhi j', hk1] at htr'
    have hzc : P.trace (encodeSecpPoint ((k : ZMod Secp256k1.n) • Secp256k1.gen)) (.gate z) = cz := by rw [htr']; cases neg j' <;> cases cz <;> rfl
    have hf := (hcz _ hne0).1 hzc; rw [exact_b2_eval_at_unique_p8 Cmat hCmat hlo hhi j, hk2] at hf; cases majOut <;> cases hf
  have hz_not_2 : (gateDirectInputsP6 P z).card ≠ 2 := by
    intro h2; cases hl : (P.lines z).left with
    | gate _ =>
        have : (gateDirectInputsP6 P z).card ≤ 1 := by unfold gateDirectInputsP6; rw [hl]; cases (P.lines z).right <;> simp
        omega
    | input a => cases hr : (P.lines z).right with
      | gate _ =>
          have : (gateDirectInputsP6 P z).card ≤ 1 := by unfold gateDirectInputsP6; rw [hl, hr]; simp
          omega
      | input b =>
          obtain ⟨ba, bb, hop⟩ := essential_surjective_p8 (hnorm z).2 cz
          apply pair_coord_cannot_force_output_p8 Cmat hCmat j a b ((hno0 z).1 a hl) ((hno0 z).2 b hr) (fun h => (hnorm z).1 (by rw [hl, hr, h])) ba bb majOut
          intro x hx hxa hxb
          exact (hcz x hx).1 (by rw [B2Program.trace_gate, P.eval_eq_lines, hl, hr, B2Program.trace_input, B2Program.trace_input, hxa, hxb, hop])
  have hz_not_FL : z ∉ F_L := by
    intro hzFL; rcases Finset.mem_image.mp hzFL with ⟨u₂, hu₂, hlc⟩
    obtain ⟨j₂, v₂, a, c₂, rfl, ha1, hlr₂, hev₂⟩ := hLmix_struct u₂ hu₂
    have hv₂_eq : v₂ = z := by
      have h1 : lmixChild (gOut j₂) = v₂ := by rw [hlmix_def]; rcases hlr₂ with ⟨p, q⟩ | ⟨p, q⟩ <;> simp [p, q]
      rw [← h1, hlc]
    subst hv₂_eq
    have hjne : j₂ ≠ j := by rintro rfl; have hlin2 := (Finset.mem_filter.mp hu₂).2.1; unfold isAndTypeB2Op at hand; simp [hlin2] at hand
    apply out_coord_cannot_force_output_p8 Cmat hCmat j₂ j hjne a ha1 (!majOut) false (xor c₂ (xor (!cz) false))
    intro x hx hmj hxa; have hval2 := hev₂ x hx; rw [(hcz x hx).2 hmj, hxa] at hval2; exact hval2
  have hle := gateDirectInputsP6_card_le_two_p8 P z
  by_cases hc0 : (gateDirectInputsP6 P z).card = 0
  · exact Or.inr (Finset.mem_sdiff.mpr ⟨Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hz_I, hc0⟩), hz_not_FL⟩)
  · have hc1 : (gateDirectInputsP6 P z).card = 1 := by omega
    rcases (isEssentialB2Op_iff_linear_or_andType _).mp (hnorm z).2 with hlin | hand'
    · exact Or.inr (Finset.mem_sdiff.mpr ⟨Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hz_I, hc1, hlin⟩), hz_not_FL⟩)
    · exact Or.inl (Finset.mem_filter.mpr ⟨hz_I, hc1, hand'⟩)

private theorem b2_exact_i1a_partner_isolated_p8 {s : ℕ}
    (Cmat : B2Circuit 513 256) (hCmat : SolvesSecpExactB2 Cmat)
    (P : B2Program 513 s) (neg : Fin 256 → Bool) (gOut : Fin 256 → Fin s)
    (hnorm : ∀ u : Fin s, (P.lines u).left ≠ (P.lines u).right ∧ isEssentialB2Op (P.lines u).op = true)
    (hno0 : ∀ u : Fin s,
      (∀ a, (P.lines u).left = .input a → 1 ≤ a.val) ∧
      (∀ a, (P.lines u).right = .input a → 1 ≤ a.val))
    (htrace_out : ∀ (x : ZMod Secp256k1.n), x ≠ 0 → ∀ j : Fin 256,
      P.trace (encodeSecpPoint (x • Secp256k1.gen)) (.gate (gOut j)) =
        xor (neg j) (Cmat.eval (encodeSecpPoint (x • Secp256k1.gen)) j))
    (leftChild rightChild : Fin s → Fin s) (A_out I_1A : Finset (Fin s))
    (hAout_def : A_out = (Finset.univ.image gOut).filter fun u => isAndTypeB2Op (P.lines u).op = true)
    (hI1A_def : I_1A = (Finset.univ \ Finset.univ.image gOut).filter fun v => (gateDirectInputsP6 P v).card = 1 ∧ isAndTypeB2Op (P.lines v).op = true)
    (hAout_children_gates : ∀ u ∈ A_out, (P.lines u).left = .gate (leftChild u) ∧ (P.lines u).right = .gate (rightChild u) ∧ leftChild u ≠ rightChild u) :
    ∀ u₁ ∈ A_out, ∀ v z : Fin s,
      ((leftChild u₁ = v ∧ rightChild u₁ = z) ∨ (leftChild u₁ = z ∧ rightChild u₁ = v)) →
      v ∈ I_1A → ∀ u₂ ∈ A_out, u₂ ≠ u₁ → leftChild u₂ ≠ z ∧ rightChild u₂ ≠ z := by
  intro u₁ hu₁ v z hvz hvI1A u₂ hu₂ hne_u
  rcases Finset.mem_filter.mp (hAout_def ▸ hu₁) with ⟨hu₁O, _⟩; rcases Finset.mem_image.mp hu₁O with ⟨j₁, _, rfl⟩
  rcases Finset.mem_filter.mp (hAout_def ▸ hu₂) with ⟨hu₂O, hand₂⟩; rcases Finset.mem_image.mp hu₂O with ⟨j₂, _, rfl⟩
  have hjne : j₁ ≠ j₂ := fun h => hne_u (congrArg gOut h.symm)
  obtain ⟨hL1, hR1, _⟩ := hAout_children_gates (gOut j₁) hu₁
  obtain ⟨hL2, hR2, _⟩ := hAout_children_gates (gOut j₂) hu₂
  obtain ⟨cL2, cR2, majOut2, hspec2⟩ := aout_child_ctrl_p8 Cmat P neg gOut htrace_out hand₂ hL2 hR2
  rcases (Finset.mem_filter.mp (hI1A_def ▸ hvI1A)).2 with ⟨hvc1, hvand⟩
  obtain ⟨a, _, cIn, _, majv, ha1, _, _, _, hvspec⟩ := i1a_struct_p8 P hnorm hno0 hvc1 hvand
  have hv_ctrl := (i1a_ctrl_from_spec_p8 hvspec).1
  have hz_det : ∃ fz : Bool → Bool, ∀ x : ZMod Secp256k1.n, x ≠ 0 →
      encodeSecpPoint (x • Secp256k1.gen) a = cIn →
      Cmat.eval (encodeSecpPoint (x • Secp256k1.gen)) j₁ = fz (P.trace (encodeSecpPoint (x • Secp256k1.gen)) (.gate z)) := by
    rcases hvz with ⟨hLv, hRz⟩ | ⟨hLz, hRv⟩
    · refine ⟨fun bz => xor (neg j₁) ((P.lines (gOut j₁)).op majv bz), fun x hx hxa => ?_⟩
      have htr := htrace_out x hx j₁; rw [B2Program.trace_gate, P.eval_eq_lines, hL1, hR1, hLv, hRz, hv_ctrl _ hxa] at htr
      exact (bool_xor_eq_iff (neg j₁) _ _).mp htr.symm
    · refine ⟨fun bz => xor (neg j₁) ((P.lines (gOut j₁)).op bz majv), fun x hx hxa => ?_⟩
      have htr := htrace_out x hx j₁; rw [B2Program.trace_gate, P.eval_eq_lines, hL1, hR1, hLz, hRv, hv_ctrl _ hxa] at htr
      exact (bool_xor_eq_iff (neg j₁) _ _).mp htr.symm
  obtain ⟨fz, hfz⟩ := hz_det
  constructor
  · intro hL2z; apply out_coord_cannot_force_output_p8 Cmat hCmat j₁ j₂ hjne a ha1 (!majOut2) cIn (fz (!cL2))
    intro x hx hm2 hxa; have hz := ((hspec2 x hx).1.mp hm2).1; rw [hL2z] at hz; rw [hfz x hx hxa, hz]
  · intro hR2z; apply out_coord_cannot_force_output_p8 Cmat hCmat j₁ j₂ hjne a ha1 (!majOut2) cIn (fz (!cR2))
    intro x hx hm2 hxa; have hz := ((hspec2 x hx).1.mp hm2).2; rw [hR2z] at hz; rw [hfz x hx hxa, hz]

private theorem b2_exact_ann_no_dup_no_two_deg2_p8 {s : ℕ}
    (Cmat : B2Circuit 513 256) (hCmat : SolvesSecpExactB2 Cmat)
    (P : B2Program 513 s) (neg : Fin 256 → Bool) (gOut : Fin 256 → Fin s)
    (htrace_out : ∀ (x : ZMod Secp256k1.n), x ≠ 0 → ∀ j : Fin 256,
      P.trace (encodeSecpPoint (x • Secp256k1.gen)) (.gate (gOut j)) =
        xor (neg j) (Cmat.eval (encodeSecpPoint (x • Secp256k1.gen)) j))
    (leftChild rightChild : Fin s → Fin s) (A_out I_1A : Finset (Fin s))
    (hAout_def : A_out = (Finset.univ.image gOut).filter fun u => isAndTypeB2Op (P.lines u).op = true)
    (hAout_children_gates : ∀ u ∈ A_out, (P.lines u).left = .gate (leftChild u) ∧ (P.lines u).right = .gate (rightChild u) ∧ leftChild u ≠ rightChild u) :
    let A_NN : Finset (Fin s) := A_out.filter fun u => leftChild u ∉ I_1A ∧ rightChild u ∉ I_1A
    (∀ u₁ ∈ A_NN, ∀ u₂ ∈ A_NN, u₁ ≠ u₂ →
      ¬ ((leftChild u₁ = leftChild u₂ ∧ rightChild u₁ = rightChild u₂) ∨
         (leftChild u₁ = rightChild u₂ ∧ rightChild u₁ = leftChild u₂))) ∧
    (∀ u ∈ A_NN,
      ¬ (2 ≤ (A_NN.filter fun w => leftChild w = leftChild u ∨ rightChild w = leftChild u).card ∧
         2 ≤ (A_NN.filter fun w => leftChild w = rightChild u ∨ rightChild w = rightChild u).card)) := by
  classical
  intro A_NN
  have hno_dup : ∀ u₁ ∈ A_NN, ∀ u₂ ∈ A_NN, u₁ ≠ u₂ →
      ¬ ((leftChild u₁ = leftChild u₂ ∧ rightChild u₁ = rightChild u₂) ∨
         (leftChild u₁ = rightChild u₂ ∧ rightChild u₁ = leftChild u₂)) := by
    intro u₁ hu₁ u₂ hu₂ hne hsame
    have hu₁A := (Finset.mem_filter.mp hu₁).1; have hu₂A := (Finset.mem_filter.mp hu₂).1
    rcases Finset.mem_filter.mp (hAout_def ▸ hu₁A) with ⟨hu₁O, hand₁⟩; rcases Finset.mem_image.mp hu₁O with ⟨j₁, _, rfl⟩
    rcases Finset.mem_filter.mp (hAout_def ▸ hu₂A) with ⟨hu₂O, _⟩; rcases Finset.mem_image.mp hu₂O with ⟨j₂, _, rfl⟩
    have hjne : j₁ ≠ j₂ := fun h => hne (congrArg gOut h)
    obtain ⟨hL1, hR1, _⟩ := hAout_children_gates (gOut j₁) hu₁A
    obtain ⟨hL2, hR2, hLR2⟩ := hAout_children_gates (gOut j₂) hu₂A
    obtain ⟨cL1, cR1, majOut1, hspec1⟩ := aout_child_ctrl_p8 Cmat P neg gOut htrace_out hand₁ hL1 hR1
    let forced2 : Bool := xor (neg j₂) (if leftChild (gOut j₁) = leftChild (gOut j₂) then (P.lines (gOut j₂)).op (!cL1) (!cR1) else (P.lines (gOut j₂)).op (!cR1) (!cL1))
    obtain ⟨k, hlo, hhi, hk1, hk2⟩ := all4_output_pair_p8 j₁ j₂ hjne (!majOut1) (!forced2)
    have hne0 := zmod_ne_zero_of_unique_range_p8 hlo hhi
    have hvals := (hspec1 _ hne0).1.mp (by rw [exact_b2_eval_at_unique_p8 Cmat hCmat hlo hhi j₁, hk1])
    have htr2 := htrace_out (k : ZMod Secp256k1.n) hne0 j₂
    rw [B2Program.trace_gate, P.eval_eq_lines, hL2, hR2, exact_b2_eval_at_unique_p8 Cmat hCmat hlo hhi j₂, hk2] at htr2
    rcases hsame with ⟨hLL, hRR⟩ | ⟨hLR, hRL⟩
    · rw [← hLL, ← hRR, hvals.1, hvals.2] at htr2; dsimp only [forced2] at htr2; simp only [hLL, ↓reduceIte] at htr2
      cases neg j₂ <;> cases (P.lines (gOut j₂)).op (!cL1) (!cR1) <;> simp at htr2
    · have hneqLL : leftChild (gOut j₁) ≠ leftChild (gOut j₂) := by rw [hLR]; exact hLR2.symm
      rw [← hRL, ← hLR, hvals.1, hvals.2] at htr2; dsimp only [forced2] at htr2; simp only [hneqLL, ↓reduceIte] at htr2
      cases neg j₂ <;> cases (P.lines (gOut j₂)).op (!cR1) (!cL1) <;> simp at htr2
  refine ⟨hno_dup, fun u hu ⟨hdL, hdR⟩ => ?_⟩
  have huA := (Finset.mem_filter.mp hu).1; rcases Finset.mem_filter.mp (hAout_def ▸ huA) with ⟨huO, hand⟩
  rcases Finset.mem_image.mp huO with ⟨j, _, rfl⟩
  obtain ⟨hL, hR, hLR_ne⟩ := hAout_children_gates (gOut j) huA
  obtain ⟨cL, cR, majOut, hspec⟩ := aout_child_ctrl_p8 Cmat P neg gOut htrace_out hand hL hR
  have hex1 : ∃ u₁ ∈ A_NN, u₁ ≠ gOut j ∧ (leftChild u₁ = leftChild (gOut j) ∨ rightChild u₁ = leftChild (gOut j)) := by
    have hpos : 0 < ((A_NN.filter fun w => leftChild w = leftChild (gOut j) ∨ rightChild w = leftChild (gOut j)).erase (gOut j)).card := by
      rw [Finset.card_erase_of_mem (Finset.mem_filter.mpr ⟨hu, Or.inl rfl⟩)]; omega
    obtain ⟨u₁, hu₁⟩ := Finset.card_pos.mp hpos; rw [Finset.mem_erase, Finset.mem_filter] at hu₁; exact ⟨u₁, hu₁.2.1, hu₁.1, hu₁.2.2⟩
  have hex3 : ∃ u₃ ∈ A_NN, u₃ ≠ gOut j ∧ (leftChild u₃ = rightChild (gOut j) ∨ rightChild u₃ = rightChild (gOut j)) := by
    have hpos : 0 < ((A_NN.filter fun w => leftChild w = rightChild (gOut j) ∨ rightChild w = rightChild (gOut j)).erase (gOut j)).card := by
      rw [Finset.card_erase_of_mem (Finset.mem_filter.mpr ⟨hu, Or.inr rfl⟩)]; omega
    obtain ⟨u₃, hu₃⟩ := Finset.card_pos.mp hpos; rw [Finset.mem_erase, Finset.mem_filter] at hu₃; exact ⟨u₃, hu₃.2.1, hu₃.1, hu₃.2.2⟩
  obtain ⟨u₁, hu₁, hu₁_ne, hu₁_read⟩ := hex1; obtain ⟨u₃, hu₃, hu₃_ne, hu₃_read⟩ := hex3
  have hu13_ne : u₁ ≠ u₃ := by
    rintro rfl; apply hno_dup u₁ hu₁ (gOut j) hu hu₁_ne
    rcases hu₁_read with h1 | h1 <;> rcases hu₃_read with h3 | h3
    · exfalso; exact hLR_ne (h1.symm.trans h3)
    · exact Or.inl ⟨h1, h3⟩
    · exact Or.inr ⟨h3, h1⟩
    · exfalso; exact hLR_ne (h1.symm.trans h3)
  have hu₁A := (Finset.mem_filter.mp hu₁).1; have hu₃A := (Finset.mem_filter.mp hu₃).1
  rcases Finset.mem_filter.mp (hAout_def ▸ hu₁A) with ⟨hu₁O, _⟩; rcases Finset.mem_image.mp hu₁O with ⟨j₁, _, rfl⟩
  rcases Finset.mem_filter.mp (hAout_def ▸ hu₃A) with ⟨hu₃O, _⟩; rcases Finset.mem_image.mp hu₃O with ⟨j₃, _, rfl⟩
  have hj1j : j₁ ≠ j := fun h => hu₁_ne (congrArg gOut h)
  have hj3j : j₃ ≠ j := fun h => hu₃_ne (congrArg gOut h)
  have hj13 : j₁ ≠ j₃ := fun h => hu13_ne (congrArg gOut h)
  have hsame_ctrl : ∀ (j' : Fin 256), j' ≠ j → gOut j' ∈ A_out → ∀ (z : Fin s) (cz : Bool),
      (∀ x : ZMod Secp256k1.n, x ≠ 0 → P.trace (encodeSecpPoint (x • Secp256k1.gen)) (.gate z) = cz → Cmat.eval (encodeSecpPoint (x • Secp256k1.gen)) j = majOut) →
      (leftChild (gOut j') = z ∨ rightChild (gOut j') = z) →
      ∃ m' : Bool, ∀ x : ZMod Secp256k1.n, x ≠ 0 → Cmat.eval (encodeSecpPoint (x • Secp256k1.gen)) j' = !m' → P.trace (encodeSecpPoint (x • Secp256k1.gen)) (.gate z) = !cz := by
    intro j' hj' hu' z cz hctrl_j hread
    have hand' := (Finset.mem_filter.mp (hAout_def ▸ hu')).2; obtain ⟨hL', hR', _⟩ := hAout_children_gates (gOut j') hu'
    obtain ⟨cL', cR', m', hsp'⟩ := aout_child_ctrl_p8 Cmat P neg gOut htrace_out hand' hL' hR'
    have hfz : ∃ cz' : Bool, ∀ x : ZMod Secp256k1.n, x ≠ 0 → Cmat.eval (encodeSecpPoint (x • Secp256k1.gen)) j' = !m' → P.trace (encodeSecpPoint (x • Secp256k1.gen)) (.gate z) = !cz' := by
      rcases hread with hLz | hRz
      · exact ⟨cL', fun x hx hm => by rw [← hLz]; exact ((hsp' x hx).1.mp hm).1⟩
      · exact ⟨cR', fun x hx hm => by rw [← hRz]; exact ((hsp' x hx).1.mp hm).2⟩
    obtain ⟨cz', hcz'⟩ := hfz
    have hcz_eq : cz' = cz := by
      by_contra hne_c; have hnot_eq : (!cz') = cz := bool_not_eq_of_ne_p8 hne_c
      obtain ⟨k, hlo, hhi, hk1, hk2⟩ := all4_output_pair_p8 j' j hj' (!m') (!majOut)
      have hne0 := zmod_ne_zero_of_unique_range_p8 hlo hhi
      have h1 : Cmat.eval (encodeSecpPoint ((k : ZMod Secp256k1.n) • Secp256k1.gen)) j' = !m' := by rw [exact_b2_eval_at_unique_p8 Cmat hCmat hlo hhi j', hk1]
      have hf := hctrl_j _ hne0 ((hcz' _ hne0 h1).trans hnot_eq)
      rw [exact_b2_eval_at_unique_p8 Cmat hCmat hlo hhi j, hk2] at hf; cases majOut <;> cases hf
    subst hcz_eq; exact ⟨m', hcz'⟩
  obtain ⟨m₁, hm₁⟩ := hsame_ctrl j₁ hj1j hu₁A (leftChild (gOut j)) cL (fun x hx => (hspec x hx).2.1) hu₁_read
  obtain ⟨m₃, hm₃⟩ := hsame_ctrl j₃ hj3j hu₃A (rightChild (gOut j)) cR (fun x hx => (hspec x hx).2.2) hu₃_read
  obtain ⟨k, hlo, hhi, hk1, hkj, hk3⟩ := all8_output_triple_p8 j₁ j j₃ hj1j hj13 hj3j.symm (!m₁) majOut (!m₃)
  have hne0 := zmod_ne_zero_of_unique_range_p8 hlo hhi
  have hzL := hm₁ _ hne0 (by rw [exact_b2_eval_at_unique_p8 Cmat hCmat hlo hhi j₁, hk1])
  have hzR := hm₃ _ hne0 (by rw [exact_b2_eval_at_unique_p8 Cmat hCmat hlo hhi j₃, hk3])
  have hnm := (hspec _ hne0).1.mpr ⟨hzL, hzR⟩
  rw [exact_b2_eval_at_unique_p8 Cmat hCmat hlo hhi j, hkj] at hnm; cases majOut <;> cases hnm

private theorem b2_exact_c1_sdirect_p8 {s : ℕ}
    (Cmat : B2Circuit 513 256) (hCmat : SolvesSecpExactB2 Cmat)
    (P : B2Program 513 s) (neg : Fin 256 → Bool) (gOut : Fin 256 → Fin s)
    (hnorm : ∀ u : Fin s, (P.lines u).left ≠ (P.lines u).right ∧ isEssentialB2Op (P.lines u).op = true)
    (htrace_out : ∀ (x : ZMod Secp256k1.n), x ≠ 0 → ∀ j : Fin 256,
      P.trace (encodeSecpPoint (x • Secp256k1.gen)) (.gate (gOut j)) =
        xor (neg j) (Cmat.eval (encodeSecpPoint (x • Secp256k1.gen)) j))
    (leftChild rightChild : Fin s → Fin s)
    (hAnd_zero : ∀ u ∈ ((Finset.univ.image gOut).filter fun u => isAndTypeB2Op (P.lines u).op = true), (gateDirectInputsP6 P u).card = 0)
    (A_MM : Finset (Fin s))
    (hAMM_same_coord : ∀ u ∈ A_MM, gateDirectInputsP6 P (rightChild u) = gateDirectInputsP6 P (leftChild u))
    (hLMM_RMM_disj : Disjoint (A_MM.image leftChild) (A_MM.image rightChild))
    (hLMM_sub : A_MM.image leftChild ⊆ ((Finset.univ \ Finset.univ.image gOut).filter fun v => (gateDirectInputsP6 P v).card = 1 ∧ isAndTypeB2Op (P.lines v).op = true)) :
    let O : Finset (Fin s) := Finset.univ.image gOut
    let I : Finset (Fin s) := Finset.univ \ O
    let L_mix : Finset (Fin s) := O.filter fun u => isLinearB2Op (P.lines u).op = true ∧ (gateDirectInputsP6 P u).card ≠ 0
    let I_2 : Finset (Fin s) := I.filter fun v => (gateDirectInputsP6 P v).card = 2
    let I_1A : Finset (Fin s) := I.filter fun v => (gateDirectInputsP6 P v).card = 1 ∧ isAndTypeB2Op (P.lines v).op = true
    let I_1L : Finset (Fin s) := I.filter fun v => (gateDirectInputsP6 P v).card = 1 ∧ isLinearB2Op (P.lines v).op = true
    let S_direct : Finset (Fin 513) := (L_mix ∪ (I_1A \ A_MM.image rightChild) ∪ I_1L).biUnion (gateDirectInputsP6 P)
    256 ≤ I_2.card + S_direct.card := by
  intro O I L_mix I_2 I_1A I_1L S_direct
  let R_MM := A_MM.image rightChild
  have hnonI2_sub : ∀ u : Fin s, u ∉ I_2 → gateDirectInputsP6 P u ⊆ S_direct := by
    intro u hu2 a ha; have hpos : (gateDirectInputsP6 P u).card ≠ 0 := Finset.card_ne_zero.mpr ⟨a, ha⟩
    by_cases huO : u ∈ O
    · rcases (isEssentialB2Op_iff_linear_or_andType _).mp (hnorm u).2 with hlin | hand
      · exact Finset.mem_biUnion.mpr ⟨u, Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨huO, hlin, hpos⟩)), ha⟩
      · exact absurd (hAnd_zero u (Finset.mem_filter.mpr ⟨huO, hand⟩)) hpos
    · have huI : u ∈ I := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, huO⟩
      have hle := gateDirectInputsP6_card_le_two_p8 P u
      have hc1 : (gateDirectInputsP6 P u).card = 1 := by by_contra hne1; exact hu2 (Finset.mem_filter.mpr ⟨huI, by omega⟩)
      rcases (isEssentialB2Op_iff_linear_or_andType _).mp (hnorm u).2 with hlin | hand
      · exact Finset.mem_biUnion.mpr ⟨u, Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨huI, hc1, hlin⟩), ha⟩
      · have huI1A : u ∈ I_1A := Finset.mem_filter.mpr ⟨huI, hc1, hand⟩
        by_cases huR : u ∈ R_MM
        · rcases Finset.mem_image.mp huR with ⟨u₀, hu₀, rfl⟩
          rw [hAMM_same_coord u₀ hu₀] at ha
          exact Finset.mem_biUnion.mpr ⟨leftChild u₀, Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_sdiff.mpr
            ⟨hLMM_sub (Finset.mem_image_of_mem leftChild hu₀), Finset.disjoint_left.mp hLMM_RMM_disj (Finset.mem_image_of_mem leftChild hu₀)⟩)), ha⟩
        · exact Finset.mem_biUnion.mpr ⟨u, Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨huI1A, huR⟩)), ha⟩
  let nz : Finset (ZMod Secp256k1.n) := Finset.univ.erase 0
  let f : {x : ZMod Secp256k1.n // x ∈ nz} → (I_2 → Bool) × (S_direct → Bool) := fun x =>
    (fun v => P.trace (encodeSecpPoint (x.1 • Secp256k1.gen)) (.gate v.1), fun a => encodeSecpPoint (x.1 • Secp256k1.gen) a.1)
  have hfinj : Function.Injective f := by
    intro x₁ x₂ hfeq; apply Subtype.ext
    have hx₁ : x₁.1 ≠ 0 := Finset.ne_of_mem_erase x₁.2; have hx₂ : x₂.1 ≠ 0 := Finset.ne_of_mem_erase x₂.2
    set xb₁ := encodeSecpPoint (x₁.1 • Secp256k1.gen); set xb₂ := encodeSecpPoint (x₂.1 • Secp256k1.gen)
    have hfst : ∀ v : I_2, P.trace xb₁ (.gate v.1) = P.trace xb₂ (.gate v.1) := fun v => congrFun (congrArg Prod.fst hfeq) v
    have hsnd : ∀ a : S_direct, xb₁ a.1 = xb₂ a.1 := fun a => congrFun (congrArg Prod.snd hfeq) a
    have hall : ∀ (idx : ℕ) (hidx : idx < s), P.trace xb₁ (.gate ⟨idx, hidx⟩) = P.trace xb₂ (.gate ⟨idx, hidx⟩) := by
      intro idx; induction idx using Nat.strong_induction_on with
      | ind idx ih =>
          intro hidx; let u : Fin s := ⟨idx, hidx⟩
          by_cases hu2 : u ∈ I_2
          · exact hfst ⟨u, hu2⟩
          · rw [B2Program.trace_gate, B2Program.trace_gate, P.eval_eq_lines, P.eval_eq_lines]
            have hL : P.trace xb₁ (P.lines u).left = P.trace xb₂ (P.lines u).left := by
              have hlt := P.lines_left_lt u; cases hl : (P.lines u).left with
              | gate v => rw [hl] at hlt; exact ih v.val hlt v.isLt
              | input a => exact hsnd ⟨a, hnonI2_sub u hu2 (by unfold gateDirectInputsP6; rw [hl]; simp)⟩
            have hR : P.trace xb₁ (P.lines u).right = P.trace xb₂ (P.lines u).right := by
              have hlt := P.lines_right_lt u; cases hr : (P.lines u).right with
              | gate v => rw [hr] at hlt; exact ih v.val hlt v.isLt
              | input a => exact hsnd ⟨a, hnonI2_sub u hu2 (by unfold gateDirectInputsP6; rw [hr]; simp)⟩
            rw [hL, hR]
    have heval_eq : Cmat.eval xb₁ = Cmat.eval xb₂ := by
      funext j; have htr := hall (gOut j).val (gOut j).isLt
      rw [htrace_out x₁.1 hx₁ j, htrace_out x₂.1 hx₂ j] at htr; exact bool_xor_inj htr
    have h1 := hCmat x₁.1; have h2 := hCmat x₂.1; unfold solvesSecpAtB2 at h1 h2; rw [heval_eq] at h1; exact h1.symm.trans h2
  have hcard_le := Fintype.card_le_of_injective f hfinj
  rw [Fintype.card_coe, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, ZMod.card,
      Fintype.card_prod, Fintype.card_fun, Fintype.card_fun, Fintype.card_coe, Fintype.card_coe, Fintype.card_bool, ← Nat.pow_add] at hcard_le
  by_contra hlt
  have hpow : 2 ^ (I_2.card + S_direct.card) ≤ 2 ^ 255 := Nat.pow_le_pow_right (by decide) (by omega)
  have hn_gt : 2 ^ 255 < Secp256k1.n - 1 := by decide
  omega

private theorem b2_exact_c5_pnn_p8 {s : ℕ}
    (leftChild rightChild zMN : Fin s → Fin s) (A_out I_1A I_non1A F_L A_MN A_NN : Finset (Fin s))
    (hAMN_def : A_MN = A_out.filter fun u => (leftChild u ∈ I_1A ∧ rightChild u ∉ I_1A) ∨ (leftChild u ∉ I_1A ∧ rightChild u ∈ I_1A))
    (hANN_def : A_NN = A_out.filter fun u => leftChild u ∉ I_1A ∧ rightChild u ∉ I_1A)
    (hzMN_def : zMN = fun u => if leftChild u ∈ I_1A then rightChild u else leftChild u)
    (hAout_child_spec : ∀ u ∈ A_out, ∀ z : Fin s, (leftChild u = z ∨ rightChild u = z) → z ∈ I_1A ∨ z ∈ I_non1A \ F_L)
    (hI1A_partner_isolated : ∀ u₁ ∈ A_out, ∀ v z : Fin s,
      ((leftChild u₁ = v ∧ rightChild u₁ = z) ∨ (leftChild u₁ = z ∧ rightChild u₁ = v)) →
      v ∈ I_1A → ∀ u₂ ∈ A_out, u₂ ≠ u₁ → leftChild u₂ ≠ z ∧ rightChild u₂ ≠ z) :
    let Z_MN : Finset (Fin s) := A_MN.image zMN
    let P_NN : Finset (Fin s) := A_NN.biUnion fun u => {leftChild u, rightChild u}
    Z_MN.card = A_MN.card ∧ Z_MN ⊆ I_non1A \ F_L ∧ P_NN ⊆ I_non1A \ F_L ∧ Disjoint Z_MN P_NN ∧ Disjoint F_L (Z_MN ∪ P_NN) := by
  intro Z_MN P_NN
  have hZMN_iso : ∀ u ∈ A_MN, zMN u ∈ I_non1A \ F_L ∧ ∀ u₂ ∈ A_out, u₂ ≠ u → leftChild u₂ ≠ zMN u ∧ rightChild u₂ ≠ zMN u := by
    intro u hu; rcases Finset.mem_filter.mp (hAMN_def ▸ hu) with ⟨huA, hLR⟩
    rcases hLR with ⟨hL1A, hRnot⟩ | ⟨hLnot, hR1A⟩
    · have hz : zMN u = rightChild u := by simp [hzMN_def, hL1A]
      rw [hz]; refine ⟨?_, hI1A_partner_isolated u huA (leftChild u) (rightChild u) (Or.inl ⟨rfl, rfl⟩) hL1A⟩
      rcases hAout_child_spec u huA (rightChild u) (Or.inr rfl) with h1A | hnon
      · exact absurd h1A hRnot
      · exact hnon
    · have hz : zMN u = leftChild u := by simp [hzMN_def, hLnot]
      rw [hz]; refine ⟨?_, hI1A_partner_isolated u huA (rightChild u) (leftChild u) (Or.inr ⟨rfl, rfl⟩) hR1A⟩
      rcases hAout_child_spec u huA (leftChild u) (Or.inl rfl) with h1A | hnon
      · exact absurd h1A hLnot
      · exact hnon
  have hZMN_inj : Set.InjOn zMN A_MN := fun u₁ hu₁ u₂ hu₂ heq => by
    by_contra hne; have hiso := (hZMN_iso u₁ hu₁).2 u₂ (Finset.mem_filter.mp (hAMN_def ▸ hu₂)).1 (Ne.symm hne)
    rcases (Finset.mem_filter.mp (hAMN_def ▸ hu₂)).2 with ⟨hL2, _⟩ | ⟨hL2, _⟩
    · exact hiso.2 ((by simp [hzMN_def, hL2] : zMN u₂ = rightChild u₂).symm.trans heq.symm)
    · exact hiso.1 ((by simp [hzMN_def, hL2] : zMN u₂ = leftChild u₂).symm.trans heq.symm)
  have hZMN_card : Z_MN.card = A_MN.card := Finset.card_image_of_injOn hZMN_inj
  have hZMN_sub : Z_MN ⊆ I_non1A \ F_L := fun z hz => by rcases Finset.mem_image.mp hz with ⟨u, hu, rfl⟩; exact (hZMN_iso u hu).1
  have hPNN_sub : P_NN ⊆ I_non1A \ F_L := fun z hz => by
    rcases Finset.mem_biUnion.mp hz with ⟨u, hu, hzu⟩; rcases Finset.mem_filter.mp (hANN_def ▸ hu) with ⟨huA, hLn, hRn⟩
    simp only [Finset.mem_insert, Finset.mem_singleton] at hzu
    rcases hzu with rfl | rfl
    · rcases hAout_child_spec u huA (leftChild u) (Or.inl rfl) with h | h <;> [exact absurd h hLn; exact h]
    · rcases hAout_child_spec u huA (rightChild u) (Or.inr rfl) with h | h <;> [exact absurd h hRn; exact h]
  have hZMN_PNN_disj : Disjoint Z_MN P_NN := Finset.disjoint_left.mpr fun z hzMN hzNN => by
    rcases Finset.mem_image.mp hzMN with ⟨u₁, hu₁, rfl⟩; rcases Finset.mem_biUnion.mp hzNN with ⟨u₂, hu₂, hzu₂⟩
    have hne : u₂ ≠ u₁ := by
      rintro rfl; rcases (Finset.mem_filter.mp (hAMN_def ▸ hu₁)).2 with ⟨hL, _⟩ | ⟨_, hR⟩
      · exact (Finset.mem_filter.mp (hANN_def ▸ hu₂)).2.1 hL
      · exact (Finset.mem_filter.mp (hANN_def ▸ hu₂)).2.2 hR
    have hiso := (hZMN_iso u₁ hu₁).2 u₂ (Finset.mem_filter.mp (hANN_def ▸ hu₂)).1 hne
    simp only [Finset.mem_insert, Finset.mem_singleton] at hzu₂; rcases hzu₂ with h | h <;> [exact hiso.1 h.symm; exact hiso.2 h.symm]
  have hFL_ZP_disj : Disjoint F_L (Z_MN ∪ P_NN) := Finset.disjoint_left.mpr fun z hzF hzZP => by
    rcases Finset.mem_union.mp hzZP with hZ | hP <;> [exact (Finset.mem_sdiff.mp (hZMN_sub hZ)).2 hzF; exact (Finset.mem_sdiff.mp (hPNN_sub hP)).2 hzF]
  exact ⟨hZMN_card, hZMN_sub, hPNN_sub, hZMN_PNN_disj, hFL_ZP_disj⟩

/-! ### S4. Shared `P8Ctx` Context & Universal `I_0A` Bounding Library (Parts 2 & 3) -/

private def andTypeTripleP8 (op : B2Op) : Bool × Bool × Bool :=
  if (op false false != op false true) && (op false false != op true false) then
    (true, true, op true true)
  else if (op false true != op false false) && (op false true != op true true) then
    (true, false, op false false)
  else if (op true false != op false false) && (op true false != op true true) then
    (false, true, op false false)
  else
    (false, false, op false false)

private theorem andTypeTripleP8_spec {op : B2Op} (hand : isAndTypeB2Op op = true) :
    ∀ a b : Bool, op a b = !(andTypeTripleP8 op).2.2 ↔
      (a = !(andTypeTripleP8 op).1 ∧ b = !(andTypeTripleP8 op).2.1) := by
  intro a b
  have hop : ∀ x y : Bool, op x y =
      if x then (if y then op true true else op true false)
      else (if y then op false true else op false false) := by
    intro x y; cases x <;> cases y <;> rfl
  rw [hop a b]; unfold andTypeTripleP8 isAndTypeB2Op isEssentialB2Op isLinearB2Op at *
  revert hand
  generalize op false false = b00; generalize op false true = b01
  generalize op true false = b10; generalize op true true = b11
  cases b00 <;> cases b01 <;> cases b10 <;> cases b11 <;> cases a <;> cases b <;> decide

private theorem bool_eq_not_of_ne_p8 {a b : Bool} (h : a ≠ b) : a = !b := by
  cases a <;> cases b <;> simp_all

private theorem xor_solve_p8 {a b c d : Bool} (h : a = xor b (xor c d)) :
    c = xor a (xor b d) := by
  cases a <;> cases b <;> cases c <;> cases d <;> simp_all

private theorem card_le_mul_of_fiber_le_p8 {α β : Type*} [DecidableEq α] [DecidableEq β]
    (S : Finset α) (T : Finset β) (f : α → β) (k : ℕ)
    (hmem : ∀ x ∈ S, f x ∈ T)
    (hfib : ∀ b ∈ T, (S.filter fun x => f x = b).card ≤ k) :
    S.card ≤ k * T.card := by
  rw [Finset.card_eq_sum_card_fiberwise (f := f) (s := S) (t := T) hmem]
  calc ∑ b ∈ T, (S.filter fun x => f x = b).card
      ≤ ∑ _b ∈ T, k := Finset.sum_le_sum hfib
    _ = k * T.card := by simp [mul_comm]

private def minMaxPairP8 {s : ℕ} (a b : Fin s) : Fin s × Fin s :=
  if a < b then (a, b) else (b, a)

private theorem minMaxPairP8_lt {s : ℕ} {a b : Fin s} (hne : a ≠ b) :
    (minMaxPairP8 a b).1 < (minMaxPairP8 a b).2 := by
  unfold minMaxPairP8; split_ifs with h
  · exact h
  · exact lt_of_le_of_ne (le_of_not_gt h) (Ne.symm hne)

private theorem minMaxPairP8_mem {s : ℕ} {S : Finset (Fin s)} {a b : Fin s} (ha : a ∈ S) (hb : b ∈ S) (hne : a ≠ b) :
    minMaxPairP8 a b ∈ (S ×ˢ S).filter fun p => p.1 < p.2 := by
  refine Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ?_, minMaxPairP8_lt hne⟩
  unfold minMaxPairP8; split_ifs <;> exact ⟨‹_›, ‹_›⟩

private theorem minMaxPairP8_eq_iff {s : ℕ} {a b c d : Fin s} (heq : minMaxPairP8 a b = minMaxPairP8 c d) :
    (a = c ∧ b = d) ∨ (a = d ∧ b = c) := by
  unfold minMaxPairP8 at heq; split_ifs at heq with h1 h2 h2
  · exact Or.inl (Prod.mk.inj heq)
  · exact Or.inr ⟨(Prod.mk.inj heq).1, (Prod.mk.inj heq).2⟩
  · exact Or.inr ⟨(Prod.mk.inj heq).2, (Prod.mk.inj heq).1⟩
  · exact Or.inl ⟨(Prod.mk.inj heq).2, (Prod.mk.inj heq).1⟩

private structure P8Ctx (s : ℕ) where
  Cmat : B2Circuit 513 256
  hCmat : SolvesSecpExactB2 Cmat
  P : B2Program 513 s
  neg : Fin 256 → Bool
  gOut : Fin 256 → Fin s
  O : Finset (Fin s)
  hO_eq : O = Finset.univ.image gOut
  hO_card : O.card = 256
  hnorm : ∀ u : Fin s, (P.lines u).left ≠ (P.lines u).right ∧ isEssentialB2Op (P.lines u).op = true
  hno0 : ∀ u : Fin s,
    (∀ a, (P.lines u).left = .input a → 1 ≤ a.val) ∧
    (∀ a, (P.lines u).right = .input a → 1 ≤ a.val)
  htrace_out : ∀ (x : ZMod Secp256k1.n), x ≠ 0 → ∀ j : Fin 256,
    P.trace (encodeSecpPoint (x • Secp256k1.gen)) (.gate (gOut j)) =
      xor (neg j) (Cmat.eval (encodeSecpPoint (x • Secp256k1.gen)) j)

namespace P8Ctx

private def I {s : ℕ} (K : P8Ctx s) : Finset (Fin s) := Finset.univ \ K.O
private def A_out {s : ℕ} (K : P8Ctx s) : Finset (Fin s) := K.O.filter fun u => isAndTypeB2Op (K.P.lines u).op = true
private def L_mix {s : ℕ} (K : P8Ctx s) : Finset (Fin s) :=
  K.O.filter fun u => isLinearB2Op (K.P.lines u).op = true ∧ (gateDirectInputsP6 K.P u).card ≠ 0
private def L_pure {s : ℕ} (K : P8Ctx s) : Finset (Fin s) :=
  K.O.filter fun u => isLinearB2Op (K.P.lines u).op = true ∧ (gateDirectInputsP6 K.P u).card = 0
private def I_2A {s : ℕ} (K : P8Ctx s) : Finset (Fin s) :=
  K.I.filter fun v => (gateDirectInputsP6 K.P v).card = 2 ∧ isAndTypeB2Op (K.P.lines v).op = true
private def I_2L {s : ℕ} (K : P8Ctx s) : Finset (Fin s) :=
  K.I.filter fun v => (gateDirectInputsP6 K.P v).card = 2 ∧ isLinearB2Op (K.P.lines v).op = true
private def I_2 {s : ℕ} (K : P8Ctx s) : Finset (Fin s) := K.I.filter fun v => (gateDirectInputsP6 K.P v).card = 2
private def I_1A {s : ℕ} (K : P8Ctx s) : Finset (Fin s) :=
  K.I.filter fun v => (gateDirectInputsP6 K.P v).card = 1 ∧ isAndTypeB2Op (K.P.lines v).op = true
private def I_1L {s : ℕ} (K : P8Ctx s) : Finset (Fin s) :=
  K.I.filter fun v => (gateDirectInputsP6 K.P v).card = 1 ∧ isLinearB2Op (K.P.lines v).op = true
private def I_0A {s : ℕ} (K : P8Ctx s) : Finset (Fin s) :=
  K.I.filter fun v => (gateDirectInputsP6 K.P v).card = 0 ∧ isAndTypeB2Op (K.P.lines v).op = true
private def I_0L {s : ℕ} (K : P8Ctx s) : Finset (Fin s) :=
  K.I.filter fun v => (gateDirectInputsP6 K.P v).card = 0 ∧ isLinearB2Op (K.P.lines v).op = true
private def I_0 {s : ℕ} (K : P8Ctx s) : Finset (Fin s) := K.I.filter fun v => (gateDirectInputsP6 K.P v).card = 0
private def I_non1A {s : ℕ} (K : P8Ctx s) : Finset (Fin s) := K.I_1L ∪ K.I_0

private def leftChild {s : ℕ} (K : P8Ctx s) (u : Fin s) : Fin s :=
  match (K.P.lines u).left with | .gate v => v | .input _ => u
private def rightChild {s : ℕ} (K : P8Ctx s) (u : Fin s) : Fin s :=
  match (K.P.lines u).right with | .gate v => v | .input _ => u
private def lmixChild {s : ℕ} (K : P8Ctx s) (u : Fin s) : Fin s :=
  match (K.P.lines u).left, (K.P.lines u).right with
  | .gate v, .input _ => v | .input _, .gate v => v | _, _ => u

private def F_L {s : ℕ} (K : P8Ctx s) : Finset (Fin s) := K.L_mix.image K.lmixChild
private def A_MM {s : ℕ} (K : P8Ctx s) : Finset (Fin s) := K.A_out.filter fun u => K.leftChild u ∈ K.I_1A ∧ K.rightChild u ∈ K.I_1A
private def A_MN {s : ℕ} (K : P8Ctx s) : Finset (Fin s) := K.A_out.filter fun u =>
  (K.leftChild u ∈ K.I_1A ∧ K.rightChild u ∉ K.I_1A) ∨ (K.leftChild u ∉ K.I_1A ∧ K.rightChild u ∈ K.I_1A)
private def A_NN {s : ℕ} (K : P8Ctx s) : Finset (Fin s) := K.A_out.filter fun u => K.leftChild u ∉ K.I_1A ∧ K.rightChild u ∉ K.I_1A
private def mMN {s : ℕ} (K : P8Ctx s) (u : Fin s) : Fin s := if K.leftChild u ∈ K.I_1A then K.leftChild u else K.rightChild u
private def zMN {s : ℕ} (K : P8Ctx s) (u : Fin s) : Fin s := if K.leftChild u ∈ K.I_1A then K.rightChild u else K.leftChild u
private def L_MM {s : ℕ} (K : P8Ctx s) : Finset (Fin s) := K.A_MM.image K.leftChild
private def R_MM {s : ℕ} (K : P8Ctx s) : Finset (Fin s) := K.A_MM.image K.rightChild
private def S_1A {s : ℕ} (K : P8Ctx s) : Finset (Fin s) := K.I_1A \ K.R_MM
private def Z_MN {s : ℕ} (K : P8Ctx s) : Finset (Fin s) := K.A_MN.image K.zMN
private def P_NN {s : ℕ} (K : P8Ctx s) : Finset (Fin s) := K.A_NN.biUnion fun u => {K.leftChild u, K.rightChild u}
private def U {s : ℕ} (K : P8Ctx s) : Finset (Fin s) := K.I_non1A \ (K.F_L ∪ (K.Z_MN ∪ K.P_NN))
private def degNN {s : ℕ} (K : P8Ctx s) (z : Fin s) : ℕ := (K.A_NN.filter fun w => K.leftChild w = z ∨ K.rightChild w = z).card
private def H {s : ℕ} (K : P8Ctx s) : Finset (Fin s) := K.P_NN.filter fun z => 2 ≤ K.degNN z
private def E_iso {s : ℕ} (K : P8Ctx s) : Finset (Fin s) := K.A_NN.filter fun u => K.degNN (K.leftChild u) = 1 ∧ K.degNN (K.rightChild u) = 1
private def A_NN_hi {s : ℕ} (K : P8Ctx s) : Finset (Fin s) := K.A_NN \ K.E_iso
private def hubNN {s : ℕ} (K : P8Ctx s) (u : Fin s) : Fin s := if K.leftChild u ∈ K.H then K.leftChild u else K.rightChild u
private def leafNN {s : ℕ} (K : P8Ctx s) (u : Fin s) : Fin s := if K.leftChild u ∈ K.H then K.rightChild u else K.leftChild u

private def coordOf {s : ℕ} (K : P8Ctx s) (v : Fin s) : Fin 513 :=
  match (K.P.lines v).left, (K.P.lines v).right with
  | .input a, .gate _ => a | .gate _, .input a => a | _, _ => ⟨0, Nat.zero_lt_succ 512⟩
private def wOf {s : ℕ} (K : P8Ctx s) (v : Fin s) : Fin s :=
  match (K.P.lines v).left, (K.P.lines v).right with
  | .input _, .gate w => w | .gate w, .input _ => w | _, _ => v
private def cInOf {s : ℕ} (K : P8Ctx s) (v : Fin s) : Bool :=
  let t := andTypeTripleP8 (K.P.lines v).op
  match (K.P.lines v).left, (K.P.lines v).right with
  | .input _, .gate _ => t.1 | .gate _, .input _ => t.2.1 | _, _ => false
private def cGOf {s : ℕ} (K : P8Ctx s) (v : Fin s) : Bool :=
  let t := andTypeTripleP8 (K.P.lines v).op
  match (K.P.lines v).left, (K.P.lines v).right with
  | .input _, .gate _ => t.2.1 | .gate _, .input _ => t.1 | _, _ => false
private def majOf {s : ℕ} (K : P8Ctx s) (v : Fin s) : Bool := (andTypeTripleP8 (K.P.lines v).op).2.2

private def S_coll {s : ℕ} (K : P8Ctx s) : Finset (Fin s) :=
  K.S_1A.filter fun v => 2 ≤ (K.S_1A.filter fun w => K.coordOf w = K.coordOf v).card
private def S_opp_coll {s : ℕ} (K : P8Ctx s) : Finset (Fin s) :=
  K.S_1A.filter fun v => ∃ w ∈ K.S_1A, K.coordOf w = K.coordOf v ∧ K.cInOf w = !(K.cInOf v)
private def P_all {s : ℕ} (K : P8Ctx s) : Finset (Fin s × Fin s) :=
  (K.S_1A ×ˢ K.S_1A).filter fun p => p.1 < p.2 ∧ K.coordOf p.1 = K.coordOf p.2
private def P_opp {s : ℕ} (K : P8Ctx s) : Finset (Fin s × Fin s) :=
  (K.S_1A ×ˢ K.S_1A).filter fun p => p.1 < p.2 ∧ K.coordOf p.1 = K.coordOf p.2 ∧ K.cInOf p.1 ≠ K.cInOf p.2
private def R_1 {s : ℕ} (K : P8Ctx s) : ℕ := K.S_1A.card - (K.S_1A.image K.coordOf).card

private def A_MN_0A {s : ℕ} (K : P8Ctx s) : Finset (Fin s) := K.A_MN.filter fun u => K.zMN u ∈ K.I_0A
private def Z_4 {s : ℕ} (K : P8Ctx s) : Finset (Fin s) := K.A_MN_0A.filter fun u => K.leftChild (K.zMN u) ∈ K.U ∧ K.rightChild (K.zMN u) ∈ K.U
private def A_NN_hi_0A {s : ℕ} (K : P8Ctx s) : Finset (Fin s) := K.A_NN_hi.filter fun u => K.leafNN u ∈ K.I_0A
private def L_00 {s : ℕ} (K : P8Ctx s) : Finset (Fin s) := K.A_NN_hi_0A.filter fun u => K.leftChild (K.leafNN u) ∈ K.U ∧ K.rightChild (K.leafNN u) ∈ K.U

private theorem gOut_inj {s : ℕ} (K : P8Ctx s) : Function.Injective K.gOut := by
  have h1 : (Finset.univ.image K.gOut).card = (Finset.univ : Finset (Fin 256)).card := by
    rw [← K.hO_eq, K.hO_card]; simp
  exact fun a b hab => Finset.injOn_of_card_image_eq h1 (Finset.mem_univ a) (Finset.mem_univ b) hab

private theorem s_coll_bounds {s : ℕ} (K : P8Ctx s) :
    K.S_coll.card ≤ 2 * K.R_1 ∧
    K.S_opp_coll.card ≤ 2 * K.R_1 ∧
    K.P_all.card ≤ K.R_1 * (K.R_1 + 1) / 2 ∧
    K.P_opp.card ≤ (if K.R_1 = 0 then 0 else ((K.R_1 + 1) / 2) * ((K.R_1 + 2) / 2)) := by
  have hsc : K.S_coll.card ≤ 2 * K.R_1 := sum_coll_le_two_mul_p8 K.S_1A K.coordOf
  have hsub_opp : K.S_opp_coll ⊆ K.S_coll := by
    intro v hv; rcases Finset.mem_filter.mp hv with ⟨hvS, w, hwS, hceq, hpol⟩
    refine Finset.mem_filter.mpr ⟨hvS, ?_⟩
    have hne : v ≠ w := by rintro rfl; cases h : K.cInOf v <;> simp [h] at hpol
    have hpair : ({v, w} : Finset (Fin s)) ⊆ K.S_1A.filter fun z => K.coordOf z = K.coordOf v := by
      intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with rfl | rfl
      · exact Finset.mem_filter.mpr ⟨hvS, rfl⟩
      · exact Finset.mem_filter.mpr ⟨hwS, hceq⟩
    have := Finset.card_le_card hpair; rw [Finset.card_pair hne] at this; exact this
  have hpa : K.P_all.card ≤ K.R_1 * (K.R_1 + 1) / 2 := sum_all_pairs_le_p8 K.S_1A K.coordOf
  have hpo : K.P_opp.card ≤ if K.R_1 = 0 then 0 else ((K.R_1 + 1) / 2) * ((K.R_1 + 2) / 2) := by
    split_ifs with h0
    · have hle : (K.S_1A.image K.coordOf).card ≤ K.S_1A.card := Finset.card_image_le
      have heq : (K.S_1A.image K.coordOf).card = K.S_1A.card := by unfold R_1 at h0; omega
      have hinj : Set.InjOn K.coordOf K.S_1A := Finset.injOn_of_card_image_eq heq
      have hemp : K.P_opp = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]; intro p hp
        rcases Finset.mem_filter.mp hp with ⟨hprod, hlt, hceq, _⟩
        rcases Finset.mem_product.mp hprod with ⟨h1, h2⟩
        exact ne_of_lt hlt (hinj h1 h2 hceq)
      rw [hemp]; simp
    · exact sum_opp_pairs_le_p8 K.S_1A K.coordOf K.cInOf
  exact ⟨hsc, le_trans (Finset.card_le_card hsub_opp) hsc, hpa, hpo⟩

private theorem out_direct {s : ℕ} (K : P8Ctx s) :
    (∀ j : Fin 256, isAndTypeB2Op (K.P.lines (K.gOut j)).op = true →
      ∀ a : Fin 513, (K.P.lines (K.gOut j)).left ≠ .input a ∧ (K.P.lines (K.gOut j)).right ≠ .input a) ∧
    (∀ u ∈ K.L_mix,
      ∃ (j : Fin 256) (v : Fin s) (a : Fin 513) (c : Bool),
        u = K.gOut j ∧ 1 ≤ a.val ∧
        ((K.P.lines u).left = .gate v ∧ (K.P.lines u).right = .input a ∨
         (K.P.lines u).left = .input a ∧ (K.P.lines u).right = .gate v) ∧
        ∀ x : ZMod Secp256k1.n, x ≠ 0 →
          K.Cmat.eval (encodeSecpPoint (x • Secp256k1.gen)) j =
            xor c (xor (K.P.trace (encodeSecpPoint (x • Secp256k1.gen)) (.gate v))
                       (encodeSecpPoint (x • Secp256k1.gen) a))) := by
  have h := b2_exact_output_direct_p8 K.Cmat K.hCmat K.P K.neg K.gOut K.hno0 K.htrace_out
  rw [← K.hO_eq] at h; exact h

private theorem lmix_child_props {s : ℕ} (K : P8Ctx s) :
    (∀ u ∈ K.L_mix, K.lmixChild u ∈ K.I_non1A) ∧ Set.InjOn K.lmixChild K.L_mix := by
  have h := b2_exact_lmix_child_p8 K.Cmat K.hCmat K.P K.neg K.gOut K.hnorm K.hno0 K.htrace_out
    K.lmixChild rfl K.L_mix K.out_direct.2
  rw [← K.hO_eq] at h; exact h

private theorem aout_children_gates {s : ℕ} (K : P8Ctx s) :
    ∀ u ∈ K.A_out, (K.P.lines u).left = .gate (K.leftChild u) ∧
      (K.P.lines u).right = .gate (K.rightChild u) ∧ K.leftChild u ≠ K.rightChild u := by
  intro u hu; rcases Finset.mem_filter.mp hu with ⟨huO, hand⟩
  rw [K.hO_eq] at huO; rcases Finset.mem_image.mp huO with ⟨j, _, rfl⟩
  cases hl : (K.P.lines (K.gOut j)).left with
  | input a => exact absurd hl (K.out_direct.1 j hand a).1
  | gate vL => cases hr : (K.P.lines (K.gOut j)).right with
    | input b => exact absurd hr (K.out_direct.1 j hand b).2
    | gate vR =>
        have hL : K.leftChild (K.gOut j) = vL := by simp [leftChild, hl]
        have hR : K.rightChild (K.gOut j) = vR := by simp [rightChild, hr]
        refine ⟨by rw [hL], by rw [hR], fun h => (K.hnorm (K.gOut j)).1 (by rw [hl, hr, ← hL, ← hR, h])⟩

private theorem aout_child_spec {s : ℕ} (K : P8Ctx s) :
    ∀ u ∈ K.A_out, ∀ z : Fin s, (K.leftChild u = z ∨ K.rightChild u = z) → z ∈ K.I_1A ∨ z ∈ K.I_non1A \ K.F_L := by
  have h := b2_exact_aout_child_spec_p8 K.Cmat K.hCmat K.P K.neg K.gOut K.hnorm K.hno0 K.htrace_out
    K.leftChild K.rightChild K.lmixChild rfl K.A_out K.L_mix K.I_1A K.I_non1A K.F_L
    (by unfold A_out; rw [K.hO_eq]) (by unfold L_mix; rw [K.hO_eq])
    (by unfold I_1A I; rw [K.hO_eq]) (by unfold I_non1A I_1L I_0 I; rw [K.hO_eq])
    rfl K.out_direct.2 K.aout_children_gates
  exact h

private theorem i1a_partner_isolated {s : ℕ} (K : P8Ctx s) :
    ∀ u₁ ∈ K.A_out, ∀ v z : Fin s,
      ((K.leftChild u₁ = v ∧ K.rightChild u₁ = z) ∨ (K.leftChild u₁ = z ∧ K.rightChild u₁ = v)) →
      v ∈ K.I_1A → ∀ u₂ ∈ K.A_out, u₂ ≠ u₁ → K.leftChild u₂ ≠ z ∧ K.rightChild u₂ ≠ z :=
  b2_exact_i1a_partner_isolated_p8 K.Cmat K.hCmat K.P K.neg K.gOut K.hnorm K.hno0 K.htrace_out
    K.leftChild K.rightChild K.A_out K.I_1A
    (by unfold A_out; rw [K.hO_eq]) (by unfold I_1A I; rw [K.hO_eq]) K.aout_children_gates

private theorem c5_pnn {s : ℕ} (K : P8Ctx s) :
    K.Z_MN.card = K.A_MN.card ∧ K.Z_MN ⊆ K.I_non1A \ K.F_L ∧ K.P_NN ⊆ K.I_non1A \ K.F_L ∧
    Disjoint K.Z_MN K.P_NN ∧ Disjoint K.F_L (K.Z_MN ∪ K.P_NN) :=
  b2_exact_c5_pnn_p8 K.leftChild K.rightChild K.zMN K.A_out K.I_1A K.I_non1A K.F_L K.A_MN K.A_NN
    rfl rfl rfl K.aout_child_spec K.i1a_partner_isolated

private theorem ann_no_dup_no_two_deg2 {s : ℕ} (K : P8Ctx s) :
    (∀ u₁ ∈ K.A_NN, ∀ u₂ ∈ K.A_NN, u₁ ≠ u₂ →
      ¬ ((K.leftChild u₁ = K.leftChild u₂ ∧ K.rightChild u₁ = K.rightChild u₂) ∨
         (K.leftChild u₁ = K.rightChild u₂ ∧ K.rightChild u₁ = K.leftChild u₂))) ∧
    (∀ u ∈ K.A_NN,
      ¬ (2 ≤ (K.A_NN.filter fun w => K.leftChild w = K.leftChild u ∨ K.rightChild w = K.leftChild u).card ∧
         2 ≤ (K.A_NN.filter fun w => K.leftChild w = K.rightChild u ∨ K.rightChild w = K.rightChild u).card)) :=
  b2_exact_ann_no_dup_no_two_deg2_p8 K.Cmat K.hCmat K.P K.neg K.gOut K.htrace_out
    K.leftChild K.rightChild K.A_out K.I_1A (by unfold A_out; rw [K.hO_eq]) K.aout_children_gates

private theorem ann_star {s : ℕ} (K : P8Ctx s) :
    K.P_NN.card = K.A_NN.card + K.E_iso.card + K.H.card ∧
    (K.H = ∅ → K.A_NN = K.E_iso) ∧
    (∀ u ∈ K.A_NN_hi,
      (K.leftChild u ∈ K.H ∧ K.rightChild u ∈ K.P_NN ∧ K.rightChild u ∉ K.H ∧ K.degNN (K.rightChild u) = 1) ∨
      (K.rightChild u ∈ K.H ∧ K.leftChild u ∈ K.P_NN ∧ K.leftChild u ∉ K.H ∧ K.degNN (K.leftChild u) = 1)) :=
  star_exact_card_p8 K.A_NN K.leftChild K.rightChild
    (fun u hu => (K.aout_children_gates u (Finset.mem_filter.mp hu).1).2.2)
    K.ann_no_dup_no_two_deg2.2 K.P_NN K.degNN K.H K.E_iso rfl rfl rfl rfl

private theorem i1a_spec {s : ℕ} (K : P8Ctx s) {v : Fin s} (hv : v ∈ K.I_1A) :
    1 ≤ (K.coordOf v).val ∧ (K.wOf v).val < v.val ∧ gateDirectInputsP6 K.P v = {K.coordOf v} ∧
    (((K.P.lines v).left = .input (K.coordOf v) ∧ (K.P.lines v).right = .gate (K.wOf v)) ∨
     ((K.P.lines v).left = .gate (K.wOf v) ∧ (K.P.lines v).right = .input (K.coordOf v))) ∧
    (∀ xb : Fin 513 → Bool,
      K.P.trace xb (.gate v) = !(K.majOf v) ↔
        (xb (K.coordOf v) = !(K.cInOf v) ∧ K.P.trace xb (.gate (K.wOf v)) = !(K.cGOf v))) := by
  rcases (Finset.mem_filter.mp hv).2 with ⟨hc1, hand⟩
  have hmin := andTypeTripleP8_spec hand
  cases hl : (K.P.lines v).left with
  | input a => cases hr : (K.P.lines v).right with
    | input b =>
        exfalso; have hab : a ≠ b := fun h => (K.hnorm v).1 (by rw [hl, hr, h])
        have hc2 : (gateDirectInputsP6 K.P v).card = 2 := by unfold gateDirectInputsP6; rw [hl, hr]; exact Finset.card_pair hab
        omega
    | gate w =>
        have hlt := K.P.lines_right_lt v; rw [hr] at hlt
        have hco : K.coordOf v = a := by simp [coordOf, hl, hr]
        have hwo : K.wOf v = w := by simp [wOf, hl, hr]
        have hci : K.cInOf v = (andTypeTripleP8 (K.P.lines v).op).1 := by simp [cInOf, hl, hr]
        have hcg : K.cGOf v = (andTypeTripleP8 (K.P.lines v).op).2.1 := by simp [cGOf, hl, hr]
        refine ⟨hco ▸ (K.hno0 v).1 a hl, hwo ▸ hlt, by unfold gateDirectInputsP6; rw [hl, hr, hco]; simp,
          Or.inl ⟨by rw [hco], by rw [hwo]⟩, fun xb => ?_⟩
        rw [B2Program.trace_gate, K.P.eval_eq_lines, hl, hr, B2Program.trace_input, hco, hwo, hci, hcg, majOf]
        exact hmin _ _
  | gate w => cases hr : (K.P.lines v).right with
    | gate _ =>
        exfalso; have hc0 : (gateDirectInputsP6 K.P v).card = 0 := by unfold gateDirectInputsP6; rw [hl, hr]; simp
        omega
    | input a =>
        have hlt := K.P.lines_left_lt v; rw [hl] at hlt
        have hco : K.coordOf v = a := by simp [coordOf, hl, hr]
        have hwo : K.wOf v = w := by simp [wOf, hl, hr]
        have hci : K.cInOf v = (andTypeTripleP8 (K.P.lines v).op).2.1 := by simp [cInOf, hl, hr]
        have hcg : K.cGOf v = (andTypeTripleP8 (K.P.lines v).op).1 := by simp [cGOf, hl, hr]
        refine ⟨hco ▸ (K.hno0 v).2 a hr, hwo ▸ hlt, by unfold gateDirectInputsP6; rw [hl, hr, hco]; simp,
          Or.inr ⟨by rw [hwo], by rw [hco]⟩, fun xb => ?_⟩
        rw [B2Program.trace_gate, K.P.eval_eq_lines, hl, hr, B2Program.trace_input, hco, hwo, hci, hcg, majOf]
        exact (hmin _ _).trans and_comm

private theorem i1a_ctrl_in {s : ℕ} (K : P8Ctx s) {v : Fin s} (hv : v ∈ K.I_1A) (xb : Fin 513 → Bool)
    (hx : xb (K.coordOf v) = K.cInOf v) : K.P.trace xb (.gate v) = K.majOf v :=
  (i1a_ctrl_from_spec_p8 (K.i1a_spec hv).2.2.2.2).1 xb hx

private theorem i1a_ctrl_w {s : ℕ} (K : P8Ctx s) {v : Fin s} (hv : v ∈ K.I_1A) (xb : Fin 513 → Bool)
    (hw : K.P.trace xb (.gate (K.wOf v)) = K.cGOf v) : K.P.trace xb (.gate v) = K.majOf v :=
  (i1a_ctrl_from_spec_p8 (K.i1a_spec hv).2.2.2.2).2 xb hw

private theorem i0a_spec {s : ℕ} (K : P8Ctx s) {z : Fin s} (hz : z ∈ K.I_0A) :
    (K.P.lines z).left = .gate (K.leftChild z) ∧ (K.P.lines z).right = .gate (K.rightChild z) ∧
    K.leftChild z ≠ K.rightChild z ∧ (K.leftChild z).val < z.val ∧ (K.rightChild z).val < z.val ∧
    ∃ cL cR maj : Bool, ∀ xb : Fin 513 → Bool,
      K.P.trace xb (.gate z) = !maj ↔
        (K.P.trace xb (.gate (K.leftChild z)) = !cL ∧ K.P.trace xb (.gate (K.rightChild z)) = !cR) := by
  rcases (Finset.mem_filter.mp hz).2 with ⟨hc0, hand⟩
  cases hl : (K.P.lines z).left with
  | input a =>
      exfalso; have hmem : a ∈ gateDirectInputsP6 K.P z := by unfold gateDirectInputsP6; rw [hl]; simp
      have := Finset.card_pos.mpr ⟨a, hmem⟩; omega
  | gate yL => cases hr : (K.P.lines z).right with
    | input b =>
        exfalso; have hmem : b ∈ gateDirectInputsP6 K.P z := by unfold gateDirectInputsP6; rw [hr]; simp
        have := Finset.card_pos.mpr ⟨b, hmem⟩; omega
    | gate yR =>
        have hL : K.leftChild z = yL := by simp [leftChild, hl]
        have hR : K.rightChild z = yR := by simp [rightChild, hr]
        have hltL := K.P.lines_left_lt z; rw [hl] at hltL
        have hltR := K.P.lines_right_lt z; rw [hr] at hltR
        obtain ⟨cL, cR, maj, hmin⟩ := andType_unique_minority_p6 hand
        refine ⟨by rw [hL], by rw [hR], fun h => (K.hnorm z).1 (by rw [hl, hr, ← hL, ← hR, h]),
          hL ▸ hltL, hR ▸ hltR, cL, cR, maj, fun xb => ?_⟩
        rw [B2Program.trace_gate, K.P.eval_eq_lines, hl, hr, hL, hR]; exact hmin _ _

private theorem gate_partition {s : ℕ} (K : P8Ctx s) (y : Fin s) :
    y ∈ K.O ∨ y ∈ K.I_2L ∨ y ∈ K.F_L ∨ y ∈ K.I_2A ∨ y ∈ (K.Z_MN ∪ K.P_NN) ∨ y ∈ K.I_1A ∨ y ∈ K.U := by
  by_cases hyO : y ∈ K.O
  · exact Or.inl hyO
  · have hyI : y ∈ K.I := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hyO⟩
    have hle := gateDirectInputsP6_card_le_two_p8 K.P y
    by_cases h2 : (gateDirectInputsP6 K.P y).card = 2
    · rcases (isEssentialB2Op_iff_linear_or_andType _).mp (K.hnorm y).2 with hl | ha
      · exact Or.inr (Or.inl (Finset.mem_filter.mpr ⟨hyI, h2, hl⟩))
      · exact Or.inr (Or.inr (Or.inr (Or.inl (Finset.mem_filter.mpr ⟨hyI, h2, ha⟩))))
    · by_cases h1 : (gateDirectInputsP6 K.P y).card = 1
      · rcases (isEssentialB2Op_iff_linear_or_andType _).mp (K.hnorm y).2 with hl | ha
        · have hyN : y ∈ K.I_non1A := Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hyI, h1, hl⟩)
          by_cases hF : y ∈ K.F_L
          · exact Or.inr (Or.inr (Or.inl hF))
          · by_cases hZP : y ∈ K.Z_MN ∪ K.P_NN
            · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hZP))))
            · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Finset.mem_sdiff.mpr ⟨hyN, fun h => by
                rcases Finset.mem_union.mp h with h1 | h2 <;> [exact hF h1; exact hZP h2]⟩))))))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (Finset.mem_filter.mpr ⟨hyI, h1, ha⟩))))))
      · have hyN : y ∈ K.I_non1A := Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hyI, by omega⟩)
        by_cases hF : y ∈ K.F_L
        · exact Or.inr (Or.inr (Or.inl hF))
        · by_cases hZP : y ∈ K.Z_MN ∪ K.P_NN
          · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hZP))))
          · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Finset.mem_sdiff.mpr ⟨hyN, fun h => by
              rcases Finset.mem_union.mp h with h1 | h2 <;> [exact hF h1; exact hZP h2]⟩))))))

private theorem aout_spec {s : ℕ} (K : P8Ctx s) {u : Fin s} (hu : u ∈ K.A_out) :
    ∃ (j : Fin 256) (cL cR majOut : Bool), u = K.gOut j ∧
      ∀ x : ZMod Secp256k1.n, x ≠ 0 →
        (K.Cmat.eval (encodeSecpPoint (x • Secp256k1.gen)) j = !majOut ↔
          (K.P.trace (encodeSecpPoint (x • Secp256k1.gen)) (.gate (K.leftChild u)) = !cL ∧
           K.P.trace (encodeSecpPoint (x • Secp256k1.gen)) (.gate (K.rightChild u)) = !cR)) ∧
        (K.P.trace (encodeSecpPoint (x • Secp256k1.gen)) (.gate (K.leftChild u)) = cL →
          K.Cmat.eval (encodeSecpPoint (x • Secp256k1.gen)) j = majOut) ∧
        (K.P.trace (encodeSecpPoint (x • Secp256k1.gen)) (.gate (K.rightChild u)) = cR →
          K.Cmat.eval (encodeSecpPoint (x • Secp256k1.gen)) j = majOut) := by
  rcases Finset.mem_filter.mp hu with ⟨huO, hand⟩; rw [K.hO_eq] at huO; rcases Finset.mem_image.mp huO with ⟨j, _, rfl⟩
  obtain ⟨hL, hR, _⟩ := K.aout_children_gates (K.gOut j) hu
  obtain ⟨cL, cR, majOut, hsp⟩ := aout_child_ctrl_p8 K.Cmat K.P K.neg K.gOut K.htrace_out hand hL hR
  exact ⟨j, cL, cR, majOut, rfl, hsp⟩

private theorem amm_props {s : ℕ} (K : P8Ctx s) {u : Fin s} (hu : u ∈ K.A_MM) :
    K.coordOf (K.rightChild u) = K.coordOf (K.leftChild u) ∧
    K.cInOf (K.rightChild u) = !(K.cInOf (K.leftChild u)) ∧
    ∃ (j : Fin 256) (majOut : Bool), u = K.gOut j ∧
      (∀ x : ZMod Secp256k1.n, x ≠ 0 →
        (K.Cmat.eval (encodeSecpPoint (x • Secp256k1.gen)) j = !majOut →
          K.P.trace (encodeSecpPoint (x • Secp256k1.gen)) (.gate (K.leftChild u)) = K.majOf (K.leftChild u) ∧
          K.P.trace (encodeSecpPoint (x • Secp256k1.gen)) (.gate (K.rightChild u)) = K.majOf (K.rightChild u)) ∧
        (encodeSecpPoint (x • Secp256k1.gen) (K.coordOf (K.leftChild u)) = !(K.cInOf (K.leftChild u)) →
          (K.Cmat.eval (encodeSecpPoint (x • Secp256k1.gen)) j = !majOut ↔
            K.P.trace (encodeSecpPoint (x • Secp256k1.gen)) (.gate (K.wOf (K.leftChild u))) = K.cGOf (K.leftChild u)) ∧
          (K.Cmat.eval (encodeSecpPoint (x • Secp256k1.gen)) j = majOut →
            K.P.trace (encodeSecpPoint (x • Secp256k1.gen)) (.gate (K.leftChild u)) = !(K.majOf (K.leftChild u)))) ∧
        (encodeSecpPoint (x • Secp256k1.gen) (K.coordOf (K.rightChild u)) = !(K.cInOf (K.rightChild u)) →
          K.Cmat.eval (encodeSecpPoint (x • Secp256k1.gen)) j = majOut →
            K.P.trace (encodeSecpPoint (x • Secp256k1.gen)) (.gate (K.rightChild u)) = !(K.majOf (K.rightChild u)))) := by
  rcases Finset.mem_filter.mp hu with ⟨huA, hL1A, hR1A⟩
  obtain ⟨j, cL, cR, majOut, rfl, hsp⟩ := K.aout_spec huA
  set v₁ := K.leftChild (K.gOut j); set v₂ := K.rightChild (K.gOut j)
  have h1 := K.i1a_spec hL1A; have h2 := K.i1a_spec hR1A
  have hmaj1 : K.majOf v₁ = !cL := by
    by_contra hne; have heq : K.majOf v₁ = cL := by cases h1 : K.majOf v₁ <;> cases h2 : cL <;> simp_all
    exact single_coord_cannot_force_output_p8 K.Cmat K.hCmat j (K.coordOf v₁) h1.1 (K.cInOf v₁) majOut
      fun x hx hxa => (hsp x hx).2.1 ((K.i1a_ctrl_in hL1A _ hxa).trans heq)
  have hmaj2 : K.majOf v₂ = !cR := by
    by_contra hne; have heq : K.majOf v₂ = cR := by cases h1 : K.majOf v₂ <;> cases h2 : cR <;> simp_all
    exact single_coord_cannot_force_output_p8 K.Cmat K.hCmat j (K.coordOf v₂) h2.1 (K.cInOf v₂) majOut
      fun x hx hxa => (hsp x hx).2.2 ((K.i1a_ctrl_in hR1A _ hxa).trans heq)
  have hcoord : K.coordOf v₂ = K.coordOf v₁ := by
    by_contra hne
    exact pair_coord_cannot_force_output_p8 K.Cmat K.hCmat j (K.coordOf v₁) (K.coordOf v₂) h1.1 h2.1 (Ne.symm hne)
      (K.cInOf v₁) (K.cInOf v₂) (!majOut) fun x hx hxa1 hxa2 =>
        (hsp x hx).1.mpr ⟨(K.i1a_ctrl_in hL1A _ hxa1).trans hmaj1, (K.i1a_ctrl_in hR1A _ hxa2).trans hmaj2⟩
  have hpol : K.cInOf v₂ = !(K.cInOf v₁) := by
    by_contra hne
    have heq : K.cInOf v₂ = K.cInOf v₁ := by cases p1 : K.cInOf v₁ <;> cases p2 : K.cInOf v₂ <;> simp_all
    exact single_coord_cannot_force_output_p8 K.Cmat K.hCmat j (K.coordOf v₁) h1.1 (K.cInOf v₁) (!majOut)
      fun x hx hxa => (hsp x hx).1.mpr ⟨(K.i1a_ctrl_in hL1A _ hxa).trans hmaj1,
        (K.i1a_ctrl_in hR1A _ (by rw [hcoord, heq]; exact hxa)).trans hmaj2⟩
  refine ⟨hcoord, hpol, j, majOut, rfl, fun x hx => ?_⟩
  refine ⟨fun hm => ?_, fun hxa => ?_, fun hxa hm => ?_⟩
  · have h := (hsp x hx).1.mp hm; rw [hmaj1, hmaj2]; exact h
  · have hv2 : K.P.trace (encodeSecpPoint (x • Secp256k1.gen)) (.gate v₂) = !cR :=
      (K.i1a_ctrl_in hR1A _ (by rw [hcoord, hpol]; exact hxa)).trans hmaj2
    constructor
    · constructor
      · intro hm; have hv1 : K.P.trace (encodeSecpPoint (x • Secp256k1.gen)) (.gate v₁) = K.majOf v₁ := by
          rw [hmaj1]; exact ((hsp x hx).1.mp hm).1
        by_contra hne
        have hw1 : K.P.trace (encodeSecpPoint (x • Secp256k1.gen)) (.gate (K.wOf v₁)) = !(K.cGOf v₁) :=
          (bool_not_eq_of_ne_p8 (Ne.symm hne)).symm
        have hbad := (h1.2.2.2.2 _).mpr ⟨hxa, hw1⟩
        rw [hv1] at hbad; cases hm1 : K.majOf v₁ <;> rw [hm1] at hbad <;> cases hbad
      · intro hw1; exact (hsp x hx).1.mpr ⟨(K.i1a_ctrl_w hL1A _ hw1).trans hmaj1, hv2⟩
    · intro hm; by_contra hne
      have hv1 : K.P.trace (encodeSecpPoint (x • Secp256k1.gen)) (.gate v₁) = !cL := by
        rw [← hmaj1]; cases hb : K.P.trace (encodeSecpPoint (x • Secp256k1.gen)) (.gate v₁) <;> cases hm1 : K.majOf v₁ <;> simp_all
      have hbad := (hsp x hx).1.mpr ⟨hv1, hv2⟩; rw [hm] at hbad; cases majOut <;> cases hbad
  · have hv1 : K.P.trace (encodeSecpPoint (x • Secp256k1.gen)) (.gate v₁) = !cL :=
      (K.i1a_ctrl_in hL1A _ (by rw [hcoord, hpol, Bool.not_not] at hxa; exact hxa)).trans hmaj1
    by_contra hne
    have hv2 : K.P.trace (encodeSecpPoint (x • Secp256k1.gen)) (.gate v₂) = !cR := by
      rw [← hmaj2]; cases hb : K.P.trace (encodeSecpPoint (x • Secp256k1.gen)) (.gate v₂) <;> cases hm2 : K.majOf v₂ <;> simp_all
    have hbad := (hsp x hx).1.mpr ⟨hv1, hv2⟩; rw [hm] at hbad; cases majOut <;> cases hbad

private theorem lmm_rmm_ctrl {s : ℕ} (K : P8Ctx s) {v : Fin s} (hv : v ∈ K.L_MM ∪ K.R_MM) :
    v ∈ K.I_1A ∧ ∃ (u_M : Fin s) (j_M : Fin 256) (majM : Bool),
      u_M ∈ K.A_MM ∧ u_M = K.gOut j_M ∧
      (∀ x : ZMod Secp256k1.n, x ≠ 0 →
        (K.Cmat.eval (encodeSecpPoint (x • Secp256k1.gen)) j_M = !majM →
          K.P.trace (encodeSecpPoint (x • Secp256k1.gen)) (.gate v) = K.majOf v) ∧
        (encodeSecpPoint (x • Secp256k1.gen) (K.coordOf v) = !(K.cInOf v) →
          K.Cmat.eval (encodeSecpPoint (x • Secp256k1.gen)) j_M = majM →
            K.P.trace (encodeSecpPoint (x • Secp256k1.gen)) (.gate v) = !(K.majOf v))) := by
  rcases Finset.mem_union.mp hv with hL | hR
  · rcases Finset.mem_image.mp hL with ⟨u, hu, rfl⟩
    obtain ⟨_, _, j, majM, rfl, hpr⟩ := K.amm_props hu
    exact ⟨(Finset.mem_filter.mp hu).2.1, K.gOut j, j, majM, hu, rfl,
      fun x hx => ⟨fun hm => ((hpr x hx).1 hm).1, fun hxa hm => (hpr x hx).2.1 hxa |>.2 hm⟩⟩
  · rcases Finset.mem_image.mp hR with ⟨u, hu, rfl⟩
    obtain ⟨_, _, j, majM, rfl, hpr⟩ := K.amm_props hu
    exact ⟨(Finset.mem_filter.mp hu).2.2, K.gOut j, j, majM, hu, rfl,
      fun x hx => ⟨fun hm => ((hpr x hx).1 hm).2, fun hxa hm => (hpr x hx).2.2 hxa hm⟩⟩

private theorem lmm_rmm_props {s : ℕ} (K : P8Ctx s) :
    Set.InjOn K.leftChild K.A_MM ∧ Set.InjOn K.rightChild K.A_MM ∧ Disjoint K.L_MM K.R_MM ∧
    K.L_MM ⊆ K.S_1A ∧ K.R_MM ⊆ K.I_1A ∧ K.R_MM.card = K.A_MM.card ∧
    (∀ u ∈ K.A_MN, K.mMN u ∈ K.S_1A ∧ K.mMN u ∉ K.L_MM) := by
  have hL_inj : Set.InjOn K.leftChild K.A_MM := fun u₁ hu₁ u₂ hu₂ heq => by
    by_contra hne
    exact (K.i1a_partner_isolated u₁ (Finset.mem_filter.mp hu₁).1 (K.rightChild u₁) (K.leftChild u₁)
      (Or.inr ⟨rfl, rfl⟩) (Finset.mem_filter.mp hu₁).2.2 u₂ (Finset.mem_filter.mp hu₂).1 (Ne.symm hne)).1 heq.symm
  have hR_inj : Set.InjOn K.rightChild K.A_MM := fun u₁ hu₁ u₂ hu₂ heq => by
    by_contra hne
    exact (K.i1a_partner_isolated u₁ (Finset.mem_filter.mp hu₁).1 (K.leftChild u₁) (K.rightChild u₁)
      (Or.inl ⟨rfl, rfl⟩) (Finset.mem_filter.mp hu₁).2.1 u₂ (Finset.mem_filter.mp hu₂).1 (Ne.symm hne)).2 heq.symm
  have hdisj : Disjoint K.L_MM K.R_MM := Finset.disjoint_left.mpr fun w hwL hwR => by
    rcases Finset.mem_image.mp hwL with ⟨u₁, hu₁, rfl⟩
    rcases Finset.mem_image.mp hwR with ⟨u₂, hu₂, heq⟩
    by_cases h12 : u₁ = u₂
    · subst h12; exact (K.aout_children_gates u₁ (Finset.mem_filter.mp hu₁).1).2.2 heq.symm
    · exact (K.i1a_partner_isolated u₁ (Finset.mem_filter.mp hu₁).1 (K.rightChild u₁) (K.leftChild u₁)
        (Or.inr ⟨rfl, rfl⟩) (Finset.mem_filter.mp hu₁).2.2 u₂ (Finset.mem_filter.mp hu₂).1 (Ne.symm h12)).2 heq
  have hL_sub_I1A : K.L_MM ⊆ K.I_1A := fun w hw => by rcases Finset.mem_image.mp hw with ⟨u, hu, rfl⟩; exact (Finset.mem_filter.mp hu).2.1
  have hR_sub_I1A : K.R_MM ⊆ K.I_1A := fun w hw => by rcases Finset.mem_image.mp hw with ⟨u, hu, rfl⟩; exact (Finset.mem_filter.mp hu).2.2
  have hL_sub_S : K.L_MM ⊆ K.S_1A := fun w hw => Finset.mem_sdiff.mpr ⟨hL_sub_I1A hw, Finset.disjoint_left.mp hdisj hw⟩
  have hmMN_not_MM : ∀ u ∈ K.A_MN, K.mMN u ∈ K.I_1A ∧ K.mMN u ∉ K.L_MM ∪ K.R_MM := by
    intro u hu; rcases Finset.mem_filter.mp hu with ⟨huA, hLR⟩
    have hm1A : K.mMN u ∈ K.I_1A := by
      rcases hLR with ⟨hL, _⟩ | ⟨hL, hR⟩
      · simp [mMN, hL]
      · simp [mMN, hL, hR]
    refine ⟨hm1A, fun hmem => ?_⟩
    obtain ⟨_, u_M, j_M, majM, huM, rfl, hM⟩ := K.lmm_rmm_ctrl hmem
    obtain ⟨j, cL, cR, majOut, rfl, hsp⟩ := K.aout_spec huA
    have hjne : j ≠ j_M := by
      rintro rfl
      have hMM := (Finset.mem_filter.mp huM).2
      rcases hLR with ⟨_, hRn⟩ | ⟨hLn, _⟩ <;> [exact hRn hMM.2; exact hLn hMM.1]
    have hcm : ∃ cm : Bool, ∀ x : ZMod Secp256k1.n, x ≠ 0 →
        K.P.trace (encodeSecpPoint (x • Secp256k1.gen)) (.gate (K.mMN (K.gOut j))) = cm →
        K.Cmat.eval (encodeSecpPoint (x • Secp256k1.gen)) j = majOut := by
      rcases hLR with ⟨hL, _⟩ | ⟨hL, _⟩
      · exact ⟨cL, fun x hx hm => (hsp x hx).2.1 (by simpa [mMN, hL] using hm)⟩
      · exact ⟨cR, fun x hx hm => (hsp x hx).2.2 (by simpa [mMN, hL] using hm)⟩
    obtain ⟨cm, hcm⟩ := hcm
    have hmaj_ne : K.majOf (K.mMN (K.gOut j)) = !cm := by
      by_contra hne; have heq : K.majOf (K.mMN (K.gOut j)) = cm := by cases hm1 : K.majOf (K.mMN (K.gOut j)) <;> cases hcm1 : cm <;> simp_all
      exact single_coord_cannot_force_output_p8 K.Cmat K.hCmat j (K.coordOf (K.mMN (K.gOut j)))
        (K.i1a_spec hm1A).1 (K.cInOf (K.mMN (K.gOut j))) majOut
        fun x hx hxa => hcm x hx ((K.i1a_ctrl_in hm1A _ hxa).trans heq)
    have hcm_eq : (!(K.majOf (K.mMN (K.gOut j)))) = cm := by rw [hmaj_ne, Bool.not_not]
    exact out_coord_cannot_force_output_p8 K.Cmat K.hCmat j j_M hjne
      (K.coordOf (K.mMN (K.gOut j))) (K.i1a_spec hm1A).1 majM (!(K.cInOf (K.mMN (K.gOut j)))) majOut
      fun x hx hmM hxa => hcm x hx (((hM x hx).2 hxa hmM).trans hcm_eq)
  refine ⟨hL_inj, hR_inj, hdisj, hL_sub_S, hR_sub_I1A, Finset.card_image_of_injOn hR_inj, fun u hu => ?_⟩
  obtain ⟨h1A, hnot⟩ := hmMN_not_MM u hu
  exact ⟨Finset.mem_sdiff.mpr ⟨h1A, fun hR => hnot (Finset.mem_union_right _ hR)⟩,
    fun hL => hnot (Finset.mem_union_left _ hL)⟩

private theorem amn_spec {s : ℕ} (K : P8Ctx s) {u : Fin s} (hu : u ∈ K.A_MN) :
    K.mMN u ∈ K.S_1A ∧ K.zMN u ∈ K.I_non1A \ K.F_L ∧
    ∃ (j : Fin 256) (cz majOut : Bool), u = K.gOut j ∧
      ∀ x : ZMod Secp256k1.n, x ≠ 0 →
        (K.P.trace (encodeSecpPoint (x • Secp256k1.gen)) (.gate (K.zMN u)) = cz →
          K.Cmat.eval (encodeSecpPoint (x • Secp256k1.gen)) j = majOut) ∧
        (K.Cmat.eval (encodeSecpPoint (x • Secp256k1.gen)) j = !majOut →
          K.P.trace (encodeSecpPoint (x • Secp256k1.gen)) (.gate (K.zMN u)) = !cz) ∧
        (encodeSecpPoint (x • Secp256k1.gen) (K.coordOf (K.mMN u)) = K.cInOf (K.mMN u) →
          K.P.trace (encodeSecpPoint (x • Secp256k1.gen)) (.gate (K.zMN u)) = !cz →
          K.Cmat.eval (encodeSecpPoint (x • Secp256k1.gen)) j = !majOut) ∧
        (encodeSecpPoint (x • Secp256k1.gen) (K.coordOf (K.mMN u)) = K.cInOf (K.mMN u) →
          K.Cmat.eval (encodeSecpPoint (x • Secp256k1.gen)) j = majOut →
          K.P.trace (encodeSecpPoint (x • Secp256k1.gen)) (.gate (K.zMN u)) = cz) := by
  have hmS := (K.lmm_rmm_props.2.2.2.2.2.2 u hu).1
  have hm1A := (Finset.mem_sdiff.mp hmS).1
  have hzM : K.zMN u ∈ K.I_non1A \ K.F_L := K.c5_pnn.2.1 (Finset.mem_image_of_mem K.zMN hu)
  rcases Finset.mem_filter.mp hu with ⟨huA, hLR⟩
  obtain ⟨j, cL, cR, majOut, rfl, hsp⟩ := K.aout_spec huA
  refine ⟨hmS, hzM, j, if K.leftChild (K.gOut j) ∈ K.I_1A then cR else cL, majOut, rfl, ?_⟩
  have hcm : ∃ cm cz : Bool, cz = (if K.leftChild (K.gOut j) ∈ K.I_1A then cR else cL) ∧
      ∀ x : ZMod Secp256k1.n, x ≠ 0 →
        (K.Cmat.eval (encodeSecpPoint (x • Secp256k1.gen)) j = !majOut ↔
          (K.P.trace (encodeSecpPoint (x • Secp256k1.gen)) (.gate (K.mMN (K.gOut j))) = !cm ∧
           K.P.trace (encodeSecpPoint (x • Secp256k1.gen)) (.gate (K.zMN (K.gOut j))) = !cz)) ∧
        (K.P.trace (encodeSecpPoint (x • Secp256k1.gen)) (.gate (K.mMN (K.gOut j))) = cm →
          K.Cmat.eval (encodeSecpPoint (x • Secp256k1.gen)) j = majOut) ∧
        (K.P.trace (encodeSecpPoint (x • Secp256k1.gen)) (.gate (K.zMN (K.gOut j))) = cz →
          K.Cmat.eval (encodeSecpPoint (x • Secp256k1.gen)) j = majOut) := by
    rcases hLR with ⟨hL, _⟩ | ⟨hL, _⟩
    · refine ⟨cL, cR, by simp [hL], fun x hx => ?_⟩
      simp only [mMN, zMN, hL, ↓reduceIte]; exact hsp x hx
    · refine ⟨cR, cL, by simp [hL], fun x hx => ?_⟩
      simp only [mMN, zMN, hL, ↓reduceIte]; exact ⟨(hsp x hx).1.trans and_comm, (hsp x hx).2.2, (hsp x hx).2.1⟩
  obtain ⟨cm, cz, hcz_eq, hpair⟩ := hcm
  rw [← hcz_eq]
  have hmaj_ne : K.majOf (K.mMN (K.gOut j)) = !cm := by
    by_contra hne; have heq : K.majOf (K.mMN (K.gOut j)) = cm := by cases hm1 : K.majOf (K.mMN (K.gOut j)) <;> cases hcm1 : cm <;> simp_all
    exact single_coord_cannot_force_output_p8 K.Cmat K.hCmat j (K.coordOf (K.mMN (K.gOut j)))
      (K.i1a_spec hm1A).1 (K.cInOf (K.mMN (K.gOut j))) majOut
      fun x hx hxa => (hpair x hx).2.1 ((K.i1a_ctrl_in hm1A _ hxa).trans heq)
  intro x hx
  refine ⟨(hpair x hx).2.2, fun hm => ((hpair x hx).1.mp hm).2,
    fun hxa hz => (hpair x hx).1.mpr ⟨(K.i1a_ctrl_in hm1A _ hxa).trans hmaj_ne, hz⟩,
    fun hxa hm => ?_⟩
  by_contra hne
  have hz : K.P.trace (encodeSecpPoint (x • Secp256k1.gen)) (.gate (K.zMN (K.gOut j))) = !cz :=
    (bool_not_eq_of_ne_p8 (Ne.symm hne)).symm
  have hbad := (hpair x hx).1.mpr ⟨(K.i1a_ctrl_in hm1A _ hxa).trans hmaj_ne, hz⟩
  rw [hm] at hbad; cases majOut <;> cases hbad

private theorem zMN_inj {s : ℕ} (K : P8Ctx s) : Set.InjOn K.zMN K.A_MN :=
  Finset.injOn_of_card_image_eq K.c5_pnn.1

private theorem ann_hi_leaf_inj {s : ℕ} (K : P8Ctx s) : Set.InjOn K.leafNN K.A_NN_hi := by
  intro u₁ hu₁ u₂ hu₂ heq; by_contra hne
  have h1 := K.ann_star.2.2 u₁ hu₁; have h2 := K.ann_star.2.2 u₂ hu₂
  have hdeg1 : K.degNN (K.leafNN u₁) = 1 := by
    rcases h1 with ⟨hL, _, _, hd⟩ | ⟨hR, _, hLn, hd⟩
    · simpa [leafNN, hL] using hd
    · simpa [leafNN, hLn] using hd
  have hpair : ({u₁, u₂} : Finset (Fin s)) ⊆
      K.A_NN.filter fun w => K.leftChild w = K.leafNN u₁ ∨ K.rightChild w = K.leafNN u₁ := by
    intro w hw; simp only [Finset.mem_insert, Finset.mem_singleton] at hw
    rcases hw with rfl | rfl
    · refine Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp hu₁).1, ?_⟩
      rcases h1 with ⟨hL, _, _, _⟩ | ⟨_, _, hLn, _⟩
      · simp [leafNN, hL]
      · simp [leafNN, hLn]
    · refine Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp hu₂).1, ?_⟩
      rw [heq]; rcases h2 with ⟨hL, _, _, _⟩ | ⟨_, _, hLn, _⟩
      · simp [leafNN, hL]
      · simp [leafNN, hLn]
  have := Finset.card_le_card hpair; rw [Finset.card_pair hne] at this; unfold degNN at hdeg1; omega

private theorem hub_same_ctrl {s : ℕ} (K : P8Ctx s) {h : Fin s} {u₁ u₂ : Fin s} (_hu₁ : u₁ ∈ K.A_out) (_hu₂ : u₂ ∈ K.A_out)
    (hne : u₁ ≠ u₂) {j₁ j₂ : Fin 256} (hj₁ : u₁ = K.gOut j₁) (hj₂ : u₂ = K.gOut j₂)
    {c₁ c₂ m₁ m₂ : Bool}
    (hctrl₁ : ∀ x : ZMod Secp256k1.n, x ≠ 0 → K.P.trace (encodeSecpPoint (x • Secp256k1.gen)) (.gate h) = c₁ →
      K.Cmat.eval (encodeSecpPoint (x • Secp256k1.gen)) j₁ = m₁)
    (hneg₂ : ∀ x : ZMod Secp256k1.n, x ≠ 0 → K.Cmat.eval (encodeSecpPoint (x • Secp256k1.gen)) j₂ = !m₂ →
      K.P.trace (encodeSecpPoint (x • Secp256k1.gen)) (.gate h) = !c₂) : c₁ = c₂ := by
  by_contra hne_c
  have hnot : (!c₂) = c₁ := bool_not_eq_of_ne_p8 (Ne.symm hne_c)
  have hjne : j₁ ≠ j₂ := fun he => hne (by rw [hj₁, hj₂, he])
  obtain ⟨k, hlo, hhi, hk1, hk2⟩ := all4_output_pair_p8 j₁ j₂ hjne (!m₁) (!m₂)
  have hne0 := zmod_ne_zero_of_unique_range_p8 hlo hhi
  have hf := hctrl₁ _ hne0 ((hneg₂ _ hne0 (by rw [exact_b2_eval_at_unique_p8 K.Cmat K.hCmat hlo hhi j₂, hk2])).trans hnot)
  rw [exact_b2_eval_at_unique_p8 K.Cmat K.hCmat hlo hhi j₁, hk1] at hf; cases m₁ <;> cases hf

private theorem ann_hi_spec {s : ℕ} (K : P8Ctx s) {u : Fin s} (hu : u ∈ K.A_NN_hi) :
    K.hubNN u ∈ K.H ∧ K.leafNN u ∈ K.P_NN ∧ K.leafNN u ∉ K.H ∧ K.degNN (K.leafNN u) = 1 ∧
    ∃ (j : Fin 256) (ch cz majOut : Bool), u = K.gOut j ∧
      (∀ x : ZMod Secp256k1.n, x ≠ 0 →
        (K.Cmat.eval (encodeSecpPoint (x • Secp256k1.gen)) j = !majOut ↔
          (K.P.trace (encodeSecpPoint (x • Secp256k1.gen)) (.gate (K.hubNN u)) = !ch ∧
           K.P.trace (encodeSecpPoint (x • Secp256k1.gen)) (.gate (K.leafNN u)) = !cz)) ∧
        (K.P.trace (encodeSecpPoint (x • Secp256k1.gen)) (.gate (K.hubNN u)) = ch →
          K.Cmat.eval (encodeSecpPoint (x • Secp256k1.gen)) j = majOut) ∧
        (K.P.trace (encodeSecpPoint (x • Secp256k1.gen)) (.gate (K.leafNN u)) = cz →
          K.Cmat.eval (encodeSecpPoint (x • Secp256k1.gen)) j = majOut)) ∧
      (∀ u_sib ∈ K.A_NN, u_sib ≠ u → (K.leftChild u_sib = K.hubNN u ∨ K.rightChild u_sib = K.hubNN u) →
        ∃ (j_sib : Fin 256) (majSib : Bool), u_sib = K.gOut j_sib ∧ j_sib ≠ j ∧
          ∀ x : ZMod Secp256k1.n, x ≠ 0 →
            (K.Cmat.eval (encodeSecpPoint (x • Secp256k1.gen)) j_sib = !majSib →
              K.P.trace (encodeSecpPoint (x • Secp256k1.gen)) (.gate (K.hubNN u)) = !ch) ∧
            (K.Cmat.eval (encodeSecpPoint (x • Secp256k1.gen)) j_sib = !majSib →
              K.P.trace (encodeSecpPoint (x • Secp256k1.gen)) (.gate (K.leafNN u)) = !cz →
              K.Cmat.eval (encodeSecpPoint (x • Secp256k1.gen)) j = !majOut) ∧
            (K.Cmat.eval (encodeSecpPoint (x • Secp256k1.gen)) j_sib = !majSib →
              K.Cmat.eval (encodeSecpPoint (x • Secp256k1.gen)) j = majOut →
              K.P.trace (encodeSecpPoint (x • Secp256k1.gen)) (.gate (K.leafNN u)) = cz)) ∧
      (∃ u_sib ∈ K.A_NN, u_sib ≠ u ∧ (K.leftChild u_sib = K.hubNN u ∨ K.rightChild u_sib = K.hubNN u)) := by
  have hst := K.ann_star.2.2 u hu
  have huA := (Finset.mem_filter.mp (Finset.mem_sdiff.mp hu).1).1
  obtain ⟨j, cL, cR, majOut, rfl, hsp⟩ := K.aout_spec huA
  have hhub : K.hubNN (K.gOut j) ∈ K.H ∧ K.leafNN (K.gOut j) ∈ K.P_NN ∧
      K.leafNN (K.gOut j) ∉ K.H ∧ K.degNN (K.leafNN (K.gOut j)) = 1 := by
    rcases hst with ⟨hL, hR1, hR2, hd⟩ | ⟨hR, hL1, hL2, hd⟩
    · dsimp only [hubNN, leafNN]; split_ifs
      exact ⟨hL, hR1, hR2, hd⟩
    · dsimp only [hubNN, leafNN]; split_ifs
      exact ⟨hR, hL1, hL2, hd⟩
  have hpair : ∃ ch cz : Bool, ∀ x : ZMod Secp256k1.n, x ≠ 0 →
      (K.Cmat.eval (encodeSecpPoint (x • Secp256k1.gen)) j = !majOut ↔
        (K.P.trace (encodeSecpPoint (x • Secp256k1.gen)) (.gate (K.hubNN (K.gOut j))) = !ch ∧
         K.P.trace (encodeSecpPoint (x • Secp256k1.gen)) (.gate (K.leafNN (K.gOut j))) = !cz)) ∧
      (K.P.trace (encodeSecpPoint (x • Secp256k1.gen)) (.gate (K.hubNN (K.gOut j))) = ch →
        K.Cmat.eval (encodeSecpPoint (x • Secp256k1.gen)) j = majOut) ∧
      (K.P.trace (encodeSecpPoint (x • Secp256k1.gen)) (.gate (K.leafNN (K.gOut j))) = cz →
        K.Cmat.eval (encodeSecpPoint (x • Secp256k1.gen)) j = majOut) := by
    rcases hst with ⟨hL, _, _, _⟩ | ⟨_, _, hL2, _⟩
    · refine ⟨cL, cR, fun x hx => ?_⟩; simp only [hubNN, leafNN, hL, ↓reduceIte]; exact hsp x hx
    · refine ⟨cR, cL, fun x hx => ?_⟩
      simp only [hubNN, leafNN, hL2, ↓reduceIte]; exact ⟨(hsp x hx).1.trans and_comm, (hsp x hx).2.2, (hsp x hx).2.1⟩
  obtain ⟨ch, cz, hpair⟩ := hpair
  refine ⟨hhub.1, hhub.2.1, hhub.2.2.1, hhub.2.2.2, j, ch, cz, majOut, rfl, hpair, ?_, ?_⟩
  · intro u_sib hus hne hread
    have husA := (Finset.mem_filter.mp hus).1
    obtain ⟨j_sib, cLs, cRs, majSib, rfl, hsps⟩ := K.aout_spec husA
    have hjne : j_sib ≠ j := fun h => hne (congrArg K.gOut h)
    have hcs : ∃ cs : Bool, ∀ x : ZMod Secp256k1.n, x ≠ 0 →
        K.Cmat.eval (encodeSecpPoint (x • Secp256k1.gen)) j_sib = !majSib →
        K.P.trace (encodeSecpPoint (x • Secp256k1.gen)) (.gate (K.hubNN (K.gOut j))) = !cs := by
      rcases hread with hL | hR
      · exact ⟨cLs, fun x hx hm => by rw [← hL]; exact ((hsps x hx).1.mp hm).1⟩
      · exact ⟨cRs, fun x hx hm => by rw [← hR]; exact ((hsps x hx).1.mp hm).2⟩
    obtain ⟨cs, hcs⟩ := hcs
    have hceq : ch = cs := K.hub_same_ctrl huA husA (Ne.symm hne) rfl rfl (fun x hx => (hpair x hx).2.1) hcs
    subst hceq
    refine ⟨j_sib, majSib, rfl, hjne, fun x hx => ⟨hcs x hx, fun hs hz => (hpair x hx).1.mpr ⟨hcs x hx hs, hz⟩,
      fun hs hm => ?_⟩⟩
    by_contra hne_z
    have hz : K.P.trace (encodeSecpPoint (x • Secp256k1.gen)) (.gate (K.leafNN (K.gOut j))) = !cz :=
      (bool_not_eq_of_ne_p8 (Ne.symm hne_z)).symm
    have hbad := (hpair x hx).1.mpr ⟨hcs x hx hs, hz⟩; rw [hm] at hbad; cases majOut <;> cases hbad
  · have hdeg2 : 2 ≤ K.degNN (K.hubNN (K.gOut j)) := (Finset.mem_filter.mp hhub.1).2
    have hmem : K.gOut j ∈ K.A_NN.filter fun w => K.leftChild w = K.hubNN (K.gOut j) ∨ K.rightChild w = K.hubNN (K.gOut j) := by
      refine Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp hu).1, ?_⟩
      rcases hst with ⟨hL, _, _, _⟩ | ⟨_, _, hL2, _⟩
      · simp [hubNN, hL]
      · simp [hubNN, hL2]
    have hpos : 0 < ((K.A_NN.filter fun w => K.leftChild w = K.hubNN (K.gOut j) ∨ K.rightChild w = K.hubNN (K.gOut j)).erase (K.gOut j)).card := by
      rw [Finset.card_erase_of_mem hmem]; unfold degNN at hdeg2; omega
    obtain ⟨u_sib, hus⟩ := Finset.card_pos.mp hpos
    rw [Finset.mem_erase, Finset.mem_filter] at hus
    exact ⟨u_sib, hus.2.1, hus.1, hus.2.2⟩

private theorem pzr_ctrl {s : ℕ} (K : P8Ctx s) {y : Fin s} (hy : y ∈ K.Z_MN ∪ K.P_NN) :
    ∃ (u' : Fin s) (j' : Fin 256) (cy' maj' : Bool),
      u' ∈ K.A_out ∧ u' = K.gOut j' ∧ (K.leftChild u' = y ∨ K.rightChild u' = y) ∧
      ∀ x : ZMod Secp256k1.n, x ≠ 0 →
        (K.P.trace (encodeSecpPoint (x • Secp256k1.gen)) (.gate y) = cy' →
          K.Cmat.eval (encodeSecpPoint (x • Secp256k1.gen)) j' = maj') ∧
        (K.Cmat.eval (encodeSecpPoint (x • Secp256k1.gen)) j' = !maj' →
          K.P.trace (encodeSecpPoint (x • Secp256k1.gen)) (.gate y) = !cy') := by
  have hex : ∃ u' ∈ K.A_out, K.leftChild u' = y ∨ K.rightChild u' = y := by
    rcases Finset.mem_union.mp hy with hZ | hP
    · rcases Finset.mem_image.mp hZ with ⟨u', hu', rfl⟩
      refine ⟨u', (Finset.mem_filter.mp hu').1, ?_⟩
      by_cases hL : K.leftChild u' ∈ K.I_1A <;> simp [zMN, hL]
    · rcases Finset.mem_biUnion.mp hP with ⟨u', hu', hyu⟩
      simp only [Finset.mem_insert, Finset.mem_singleton] at hyu
      exact ⟨u', (Finset.mem_filter.mp hu').1, hyu.imp Eq.symm Eq.symm⟩
  obtain ⟨u', hu', hread⟩ := hex
  obtain ⟨j', cL, cR, maj', rfl, hsp⟩ := K.aout_spec hu'
  rcases hread with hL | hR
  · exact ⟨K.gOut j', j', cL, maj', hu', rfl, Or.inl hL, fun x hx =>
      ⟨fun h => (hsp x hx).2.1 (by rwa [hL]), fun hm => by rw [← hL]; exact ((hsp x hx).1.mp hm).1⟩⟩
  · exact ⟨K.gOut j', j', cR, maj', hu', rfl, Or.inr hR, fun x hx =>
      ⟨fun h => (hsp x hx).2.2 (by rwa [hR]), fun hm => by rw [← hR]; exact ((hsp x hx).1.mp hm).2⟩⟩

private theorem pzr_ctrl_avoid {s : ℕ} (K : P8Ctx s) {y : Fin s} (hy : y ∈ K.Z_MN ∪ K.P_NN) (u_avoid : Fin s)
    (havoid : K.leftChild u_avoid = y ∨ K.rightChild u_avoid = y → y ∈ K.H) :
    ∃ (u' : Fin s) (j' : Fin 256) (cy' maj' : Bool),
      u' ∈ K.A_out ∧ u' = K.gOut j' ∧ u' ≠ u_avoid ∧ (K.leftChild u' = y ∨ K.rightChild u' = y) ∧
      ∀ x : ZMod Secp256k1.n, x ≠ 0 →
        (K.P.trace (encodeSecpPoint (x • Secp256k1.gen)) (.gate y) = cy' →
          K.Cmat.eval (encodeSecpPoint (x • Secp256k1.gen)) j' = maj') ∧
        (K.Cmat.eval (encodeSecpPoint (x • Secp256k1.gen)) j' = !maj' →
          K.P.trace (encodeSecpPoint (x • Secp256k1.gen)) (.gate y) = !cy') := by
  by_cases hH : y ∈ K.H
  · have hdeg2 : 2 ≤ K.degNN y := (Finset.mem_filter.mp hH).2
    let F := K.A_NN.filter fun w => K.leftChild w = y ∨ K.rightChild w = y
    have hpos : 0 < (F.erase u_avoid).card := by
      have hle := Finset.card_erase_le (s := F) (a := u_avoid)
      by_cases hm : u_avoid ∈ F
      · rw [Finset.card_erase_of_mem hm]; unfold F degNN at *; omega
      · rw [Finset.erase_eq_of_notMem hm]; unfold F degNN at *; omega
    obtain ⟨u', hu'⟩ := Finset.card_pos.mp hpos; rw [Finset.mem_erase, Finset.mem_filter] at hu'
    have hu'A := (Finset.mem_filter.mp hu'.2.1).1
    obtain ⟨j', cL, cR, maj', rfl, hsp⟩ := K.aout_spec hu'A
    rcases hu'.2.2 with hL | hR
    · exact ⟨K.gOut j', j', cL, maj', hu'A, rfl, hu'.1, Or.inl hL, fun x hx =>
        ⟨fun h => (hsp x hx).2.1 (by rwa [hL]), fun hm => by rw [← hL]; exact ((hsp x hx).1.mp hm).1⟩⟩
    · exact ⟨K.gOut j', j', cR, maj', hu'A, rfl, hu'.1, Or.inr hR, fun x hx =>
        ⟨fun h => (hsp x hx).2.2 (by rwa [hR]), fun hm => by rw [← hR]; exact ((hsp x hx).1.mp hm).2⟩⟩
  · obtain ⟨u', j', cy', maj', hu'A, rfl, hread, hsp⟩ := K.pzr_ctrl hy
    have hne : K.gOut j' ≠ u_avoid := fun h => hH (havoid (h ▸ hread))
    exact ⟨K.gOut j', j', cy', maj', hu'A, rfl, hne, hread, hsp⟩

private theorem i2a_spec {s : ℕ} (K : P8Ctx s) {y : Fin s} (hy : y ∈ K.I_2A) :
    ∃ (a b : Fin 513) (ca cb maj : Bool), 1 ≤ a.val ∧ 1 ≤ b.val ∧ a ≠ b ∧
      (K.P.lines y).left = .input a ∧ (K.P.lines y).right = .input b ∧
      (∀ xb : Fin 513 → Bool, K.P.trace xb (.gate y) = !maj ↔ (xb a = !ca ∧ xb b = !cb)) ∧
      (∀ xb : Fin 513 → Bool, xb a = ca → K.P.trace xb (.gate y) = maj) ∧
      (∀ xb : Fin 513 → Bool, xb b = cb → K.P.trace xb (.gate y) = maj) := by
  rcases (Finset.mem_filter.mp hy).2 with ⟨hc2, hand⟩
  cases hl : (K.P.lines y).left with
  | gate _ =>
      exfalso; have : (gateDirectInputsP6 K.P y).card ≤ 1 := by unfold gateDirectInputsP6; rw [hl]; cases (K.P.lines y).right <;> simp
      omega
  | input a => cases hr : (K.P.lines y).right with
    | gate _ =>
        exfalso; have : (gateDirectInputsP6 K.P y).card ≤ 1 := by unfold gateDirectInputsP6; rw [hl, hr]; simp
        omega
    | input b =>
        have hab : a ≠ b := fun h => (K.hnorm y).1 (by rw [hl, hr, h])
        obtain ⟨ca, cb, maj, hmin⟩ := andType_unique_minority_p6 hand
        refine ⟨a, b, ca, cb, maj, (K.hno0 y).1 a hl, (K.hno0 y).2 b hr, hab, rfl, rfl,
          fun xb => by rw [B2Program.trace_gate, K.P.eval_eq_lines, hl, hr, B2Program.trace_input, B2Program.trace_input]; exact hmin _ _,
          fun xb hxa => by rw [B2Program.trace_gate, K.P.eval_eq_lines, hl, hr, B2Program.trace_input, B2Program.trace_input, hxa]; exact andType_ctrl_left_p6 hmin _,
          fun xb hxb => by rw [B2Program.trace_gate, K.P.eval_eq_lines, hl, hr, B2Program.trace_input, B2Program.trace_input, hxb]; exact andType_ctrl_right_p6 hmin _⟩

private theorem i2l_spec {s : ℕ} (K : P8Ctx s) {y : Fin s} (hy : y ∈ K.I_2L) :
    ∃ (a b : Fin 513) (c0 : Bool), 1 ≤ a.val ∧ 1 ≤ b.val ∧ a ≠ b ∧
      (K.P.lines y).left = .input a ∧ (K.P.lines y).right = .input b ∧
      ∀ xb : Fin 513 → Bool, K.P.trace xb (.gate y) = xor c0 (xor (xb a) (xb b)) := by
  rcases (Finset.mem_filter.mp hy).2 with ⟨hc2, hlin⟩
  cases hl : (K.P.lines y).left with
  | gate _ =>
      exfalso; have : (gateDirectInputsP6 K.P y).card ≤ 1 := by unfold gateDirectInputsP6; rw [hl]; cases (K.P.lines y).right <;> simp
      omega
  | input a => cases hr : (K.P.lines y).right with
    | gate _ =>
        exfalso; have : (gateDirectInputsP6 K.P y).card ≤ 1 := by unfold gateDirectInputsP6; rw [hl, hr]; simp
        omega
    | input b =>
        have hab : a ≠ b := fun h => (K.hnorm y).1 (by rw [hl, hr, h])
        obtain ⟨c0, hc0⟩ := linear_eq_xor_const hlin
        refine ⟨a, b, c0, (K.hno0 y).1 a hl, (K.hno0 y).2 b hr, hab, rfl, rfl, fun xb => ?_⟩
        rw [B2Program.trace_gate, K.P.eval_eq_lines, hl, hr, B2Program.trace_input, B2Program.trace_input, hc0]

private theorem i1l_spec {s : ℕ} (K : P8Ctx s) {z : Fin s} (hz : z ∈ K.I_1L) :
    ∃ (a : Fin 513) (y : Fin s) (c0 : Bool), 1 ≤ a.val ∧ y.val < z.val ∧
      ((K.P.lines z).left = .input a ∧ (K.P.lines z).right = .gate y ∨
       (K.P.lines z).left = .gate y ∧ (K.P.lines z).right = .input a) ∧
      ∀ xb : Fin 513 → Bool, K.P.trace xb (.gate z) = xor c0 (xor (K.P.trace xb (.gate y)) (xb a)) := by
  rcases (Finset.mem_filter.mp hz).2 with ⟨hc1, hlin⟩
  obtain ⟨c0, hc0⟩ := linear_eq_xor_const hlin
  cases hl : (K.P.lines z).left with
  | input a => cases hr : (K.P.lines z).right with
    | input b =>
        exfalso; have hab : a ≠ b := fun h => (K.hnorm z).1 (by rw [hl, hr, h])
        have hc2 : (gateDirectInputsP6 K.P z).card = 2 := by unfold gateDirectInputsP6; rw [hl, hr]; exact Finset.card_pair hab
        omega
    | gate y =>
        have hlt := K.P.lines_right_lt z; rw [hr] at hlt
        refine ⟨a, y, c0, (K.hno0 z).1 a hl, hlt, Or.inl ⟨rfl, rfl⟩, fun xb => ?_⟩
        rw [B2Program.trace_gate, K.P.eval_eq_lines, hl, hr, B2Program.trace_input, hc0]
        cases c0 <;> cases xb a <;> cases K.P.trace xb (.gate y) <;> rfl
  | gate y => cases hr : (K.P.lines z).right with
    | gate _ =>
        exfalso; have hc0' : (gateDirectInputsP6 K.P z).card = 0 := by unfold gateDirectInputsP6; rw [hl, hr]; simp
        omega
    | input a =>
        have hlt := K.P.lines_left_lt z; rw [hl] at hlt
        refine ⟨a, y, c0, (K.hno0 z).2 a hr, hlt, Or.inr ⟨rfl, rfl⟩, fun xb => ?_⟩
        rw [B2Program.trace_gate, K.P.eval_eq_lines, hl, hr, B2Program.trace_input, hc0]

private theorem amm_bound {s : ℕ} (K : P8Ctx s) : K.A_MM.card ≤ 2 * K.R_1 + K.U.card := by
  let A_coll := K.A_MM.filter fun u => K.leftChild u ∈ K.S_coll
  let A_good := K.A_MM \ A_coll
  have hsub : A_coll ⊆ K.A_MM := Finset.filter_subset _ _
  have hpart : K.A_MM.card = A_coll.card + A_good.card := by
    have h : A_good.card + A_coll.card = K.A_MM.card := Finset.card_sdiff_add_card_eq_card hsub; omega
  have hcoll_le : A_coll.card ≤ 2 * K.R_1 := by
    have hle : A_coll.card ≤ K.S_coll.card :=
      Finset.card_le_card_of_injOn K.leftChild
        (fun u hu => Finset.mem_coe.mpr (Finset.mem_filter.mp (Finset.mem_coe.mp hu)).2)
        (K.lmm_rmm_props.1.mono (Finset.coe_subset.mpr hsub))
    exact le_trans hle K.s_coll_bounds.1
  have hgood_mem : ∀ u ∈ A_good, K.wOf (K.leftChild u) ∈ K.U := by
    intro u hu; rcases Finset.mem_sdiff.mp hu with ⟨huMM, hunC⟩
    have hv1S : K.leftChild u ∈ K.S_1A := K.lmm_rmm_props.2.2.2.1 (Finset.mem_image_of_mem K.leftChild huMM)
    have hv1nC : K.leftChild u ∉ K.S_coll := fun h => hunC (Finset.mem_filter.mpr ⟨huMM, h⟩)
    have hv1_1A := (Finset.mem_filter.mp huMM).2.1
    obtain ⟨_, _, j, majOut, rfl, hpr⟩ := K.amm_props huMM
    set v₁ := K.leftChild (K.gOut j); set a := K.coordOf v₁; set w := K.wOf v₁
    have ha1 : 1 ≤ a.val := (K.i1a_spec hv1_1A).1
    have hw_lt_v1 : w.val < v₁.val := (K.i1a_spec hv1_1A).2.1
    have hv1_lt_u : v₁.val < (K.gOut j).val := by
      have hL := (K.aout_children_gates (K.gOut j) (Finset.mem_filter.mp huMM).1).1
      have hlt := K.P.lines_left_lt (K.gOut j); rw [hL] at hlt; exact hlt
    have hrule : ∀ x : ZMod Secp256k1.n, x ≠ 0 → encodeSecpPoint (x • Secp256k1.gen) a = !(K.cInOf v₁) →
        ∀ bw : Bool, K.P.trace (encodeSecpPoint (x • Secp256k1.gen)) (.gate w) = bw →
        K.Cmat.eval (encodeSecpPoint (x • Secp256k1.gen)) j = (if bw = K.cGOf v₁ then !majOut else majOut) := by
      intro x hx hxa bw hbw
      have hiff := ((hpr x hx).2.1 hxa).1
      by_cases hcg : bw = K.cGOf v₁
      · simp only [hcg, ↓reduceIte]; exact hiff.mpr (hbw.trans hcg)
      · simp only [hcg, ↓reduceIte]; by_contra hne
        have hnm := (bool_not_eq_of_ne_p8 (Ne.symm hne)).symm
        have hbad := hiff.mp hnm; rw [hbw] at hbad; exact hcg hbad
    rcases K.gate_partition w with hwO | hw2L | hwFL | hw2A | hwZP | hw1A | hwU
    · exfalso; rw [K.hO_eq] at hwO; rcases Finset.mem_image.mp hwO with ⟨j', _, hw_eq⟩
      have hjne : j ≠ j' := by rintro rfl; rw [← hw_eq] at hw_lt_v1; omega
      exact out_coord_cannot_force_output_p8 K.Cmat K.hCmat j j' hjne a ha1 false (!(K.cInOf v₁))
        (if xor (K.neg j') false = K.cGOf v₁ then !majOut else majOut) fun x hx hj' hxa =>
        hrule x hx hxa (xor (K.neg j') false) (by have htr := K.htrace_out x hx j'; rw [hw_eq, hj'] at htr; exact htr)
    · exfalso; obtain ⟨b, c, c0, hb1, hc1, _, _, _, hev⟩ := K.i2l_spec hw2L
      let T : Finset (Fin 513) := {a, b, c}
      have hT1 : ∀ d ∈ T, 1 ≤ d.val := fun d hd => by simp only [T, Finset.mem_insert, Finset.mem_singleton] at hd; rcases hd with rfl | rfl | rfl <;> assumption
      have hT4 : T.card ≤ 4 := le_trans (Finset.card_insert_le _ _) (by have := Finset.card_le_two (a := b) (b := c); omega)
      let f : Fin 513 → Bool := fun d => if d = a then !(K.cInOf v₁) else false
      exact finset4_513_cannot_force_output_p8 K.Cmat K.hCmat j T hT1 hT4 f
        (if xor c0 (xor (f b) (f c)) = K.cGOf v₁ then !majOut else majOut) fun x hx hmatch => by
        have hxa : encodeSecpPoint (x • Secp256k1.gen) a = !(K.cInOf v₁) := by simpa [f] using hmatch a (by simp [T])
        have hxb : encodeSecpPoint (x • Secp256k1.gen) b = f b := hmatch b (by simp [T])
        have hxc : encodeSecpPoint (x • Secp256k1.gen) c = f c := hmatch c (by simp [T])
        exact hrule x hx hxa _ (by rw [hev, hxb, hxc])
    · exfalso; rcases Finset.mem_image.mp hwFL with ⟨u', hu', hlc⟩
      obtain ⟨j', v', d, c', rfl, hd1, hlr', hev'⟩ := K.out_direct.2 u' hu'
      have hv'_eq : v' = w := by
        have h1 : K.lmixChild (K.gOut j') = v' := by rcases hlr' with ⟨p, q⟩ | ⟨p, q⟩ <;> simp [lmixChild, p, q]
        rw [← h1, hlc]
      subst hv'_eq
      have hjne : j ≠ j' := by
        rintro rfl; have ha := (Finset.mem_filter.mp (Finset.mem_filter.mp huMM).1).2
        have hl := (Finset.mem_filter.mp hu').2.1; unfold isAndTypeB2Op at ha; simp [hl] at ha
      let T : Finset (Fin 513) := {a, d}
      let f : Fin 513 → Bool := fun t => if t = a then !(K.cInOf v₁) else false
      have hT1 : ∀ t ∈ T, 1 ≤ t.val := fun t ht => by simp only [T, Finset.mem_insert, Finset.mem_singleton] at ht; rcases ht with rfl | rfl <;> assumption
      have hT3 : T.card ≤ 3 := le_trans Finset.card_le_two (by decide)
      exact pair_out_finset3_cannot_force_output_p8 K.Cmat K.hCmat j j' hjne T hT1 hT3 f false
        (if xor c' (f d) = K.cGOf v₁ then !majOut else majOut) fun x hx hj' hmatch => by
        have hxa : encodeSecpPoint (x • Secp256k1.gen) a = !(K.cInOf v₁) := by simpa [f] using hmatch a (by simp [T])
        have hxd : encodeSecpPoint (x • Secp256k1.gen) d = f d := hmatch d (by simp [T])
        have hval := hev' x hx; rw [hj', hxd] at hval
        have hw_val : K.P.trace (encodeSecpPoint (x • Secp256k1.gen)) (.gate w) = xor c' (f d) := by
          have hs := xor_solve_p8 hval; simpa using hs
        exact hrule x hx hxa _ hw_val
    · exfalso; obtain ⟨b, c, cb, cc, majw, hb1, hc1, _, _, _, hspecw, _, _⟩ := K.i2a_spec hw2A
      let T : Finset (Fin 513) := {a, b, c}
      have hT1 : ∀ d ∈ T, 1 ≤ d.val := fun d hd => by simp only [T, Finset.mem_insert, Finset.mem_singleton] at hd; rcases hd with rfl | rfl | rfl <;> assumption
      have hT4 : T.card ≤ 4 := le_trans (Finset.card_insert_le _ _) (by have := Finset.card_le_two (a := b) (b := c); omega)
      let f : Fin 513 → Bool := fun d => if d = a then !(K.cInOf v₁) else false
      let bw : Bool := if (f b = !cb ∧ f c = !cc) then !majw else majw
      exact finset4_513_cannot_force_output_p8 K.Cmat K.hCmat j T hT1 hT4 f
        (if bw = K.cGOf v₁ then !majOut else majOut) fun x hx hmatch => by
        have hxa : encodeSecpPoint (x • Secp256k1.gen) a = !(K.cInOf v₁) := by simpa [f] using hmatch a (by simp [T])
        have hxb : encodeSecpPoint (x • Secp256k1.gen) b = f b := hmatch b (by simp [T])
        have hxc : encodeSecpPoint (x • Secp256k1.gen) c = f c := hmatch c (by simp [T])
        have hwv : K.P.trace (encodeSecpPoint (x • Secp256k1.gen)) (.gate w) = bw := by
          dsimp only [bw]; split_ifs with hcond
          · exact (hspecw _).mpr ⟨hxb.trans hcond.1, hxc.trans hcond.2⟩
          · by_contra hne
            have hnm := (bool_not_eq_of_ne_p8 (Ne.symm hne)).symm
            have ⟨h1, h2⟩ := (hspecw _).mp hnm; rw [hxb] at h1; rw [hxc] at h2; exact hcond ⟨h1, h2⟩
        exact hrule x hx hxa bw hwv
    · exfalso; obtain ⟨u', j', cw', maj', _, rfl, hread, hsp'⟩ := K.pzr_ctrl hwZP
      have hjne : j ≠ j' := by
        rintro rfl; rcases hread with hL | hR
        · change v₁ = w at hL; rw [← hL] at hw_lt_v1; exact lt_irrefl _ hw_lt_v1
        · have hwI : w ∈ K.I_non1A := by
            rcases Finset.mem_union.mp hwZP with hZ | hP
            · exact (Finset.mem_sdiff.mp (K.c5_pnn.2.1 hZ)).1
            · exact (Finset.mem_sdiff.mp (K.c5_pnn.2.2.1 hP)).1
          have hR1A := (Finset.mem_filter.mp huMM).2.2; rw [hR] at hR1A
          rcases Finset.mem_union.mp hwI with h1L | h0
          · have ha := (Finset.mem_filter.mp hR1A).2.2; unfold isAndTypeB2Op at ha
            simp [(Finset.mem_filter.mp h1L).2.2] at ha
          · have h1 := (Finset.mem_filter.mp hR1A).2.1; have h0' := (Finset.mem_filter.mp h0).2; omega
      exact out_coord_cannot_force_output_p8 K.Cmat K.hCmat j j' hjne a ha1 (!maj') (!(K.cInOf v₁))
        (if (!cw') = K.cGOf v₁ then !majOut else majOut) fun x hx hj' hxa =>
        hrule x hx hxa (!cw') ((hsp' x hx).2 hj')
    · exfalso; set b := K.coordOf w
      have hb1 : 1 ≤ b.val := (K.i1a_spec hw1A).1
      by_cases hba : b = a
      · by_cases hpol : K.cInOf w = !(K.cInOf v₁)
        · exact single_coord_cannot_force_output_p8 K.Cmat K.hCmat j a ha1 (!(K.cInOf v₁))
            (if K.majOf w = K.cGOf v₁ then !majOut else majOut) fun x hx hxa =>
            hrule x hx hxa (K.majOf w) (K.i1a_ctrl_in hw1A _ (by rw [← hba] at hxa; rw [hpol]; exact hxa))
        · have hpol_eq : K.cInOf w = K.cInOf v₁ := by cases p1 : K.cInOf w <;> cases p2 : K.cInOf v₁ <;> simp_all
          by_cases hwR : w ∈ K.R_MM
          · rcases Finset.mem_image.mp hwR with ⟨uM', huM', hw_eq⟩
            have huM'_ne : uM' ≠ K.gOut j := by
              rintro rfl; have hpolR := (K.amm_props huMM).2.1
              rw [hw_eq] at hpolR; rw [hpol_eq] at hpolR; cases hci : K.cInOf v₁ <;> rw [hci] at hpolR <;> cases hpolR
            have hvL'_ne : K.leftChild uM' ≠ v₁ := fun h => huM'_ne (K.lmm_rmm_props.1 huM' huMM h)
            have hvL'_S : K.leftChild uM' ∈ K.S_1A := K.lmm_rmm_props.2.2.2.1 (Finset.mem_image_of_mem K.leftChild huM')
            have hvL'_coord : K.coordOf (K.leftChild uM') = a := by
              have hc := (K.amm_props huM').1; rw [hw_eq] at hc; exact hc.symm.trans hba
            apply hv1nC; refine Finset.mem_filter.mpr ⟨hv1S, ?_⟩
            have hpair : ({v₁, K.leftChild uM'} : Finset (Fin s)) ⊆ K.S_1A.filter fun z => K.coordOf z = a := by
              intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
              rcases hz with rfl | rfl
              · exact Finset.mem_filter.mpr ⟨hv1S, rfl⟩
              · exact Finset.mem_filter.mpr ⟨hvL'_S, hvL'_coord⟩
            have := Finset.card_le_card hpair; rw [Finset.card_pair (Ne.symm hvL'_ne)] at this; exact this
          · have hwS : w ∈ K.S_1A := Finset.mem_sdiff.mpr ⟨hw1A, hwR⟩
            have hw_ne : w ≠ v₁ := fun h => by rw [h] at hw_lt_v1; exact lt_irrefl _ hw_lt_v1
            apply hv1nC; refine Finset.mem_filter.mpr ⟨hv1S, ?_⟩
            have hpair : ({v₁, w} : Finset (Fin s)) ⊆ K.S_1A.filter fun z => K.coordOf z = a := by
              intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
              rcases hz with rfl | rfl
              · exact Finset.mem_filter.mpr ⟨hv1S, rfl⟩
              · exact Finset.mem_filter.mpr ⟨hwS, hba⟩
            have := Finset.card_le_card hpair; rw [Finset.card_pair (Ne.symm hw_ne)] at this; exact this
      · exact pair_coord_cannot_force_output_p8 K.Cmat K.hCmat j a b ha1 hb1 (Ne.symm hba)
          (!(K.cInOf v₁)) (K.cInOf w) (if K.majOf w = K.cGOf v₁ then !majOut else majOut)
          fun x hx hxa hxb => hrule x hx hxa (K.majOf w) (K.i1a_ctrl_in hw1A _ hxb)
    · exact hwU
  have hgood_inj : Set.InjOn (fun u => K.wOf (K.leftChild u)) A_good := by
    intro u₁ hu₁ u₂ hu₂ heq; by_contra hne
    rcases Finset.mem_sdiff.mp hu₁ with ⟨hu₁MM, hunC₁⟩
    rcases Finset.mem_sdiff.mp hu₂ with ⟨hu₂MM, _⟩
    have hv1S : K.leftChild u₁ ∈ K.S_1A := K.lmm_rmm_props.2.2.2.1 (Finset.mem_image_of_mem K.leftChild hu₁MM)
    have hv2S : K.leftChild u₂ ∈ K.S_1A := K.lmm_rmm_props.2.2.2.1 (Finset.mem_image_of_mem K.leftChild hu₂MM)
    have hv1nC : K.leftChild u₁ ∉ K.S_coll := fun h => hunC₁ (Finset.mem_filter.mpr ⟨hu₁MM, h⟩)
    have hv_ne : K.leftChild u₁ ≠ K.leftChild u₂ := fun h => hne (K.lmm_rmm_props.1 hu₁MM hu₂MM h)
    have ha_ne : K.coordOf (K.leftChild u₁) ≠ K.coordOf (K.leftChild u₂) := by
      intro hceq; apply hv1nC; refine Finset.mem_filter.mpr ⟨hv1S, ?_⟩
      have hpair : ({K.leftChild u₁, K.leftChild u₂} : Finset (Fin s)) ⊆
          K.S_1A.filter fun z => K.coordOf z = K.coordOf (K.leftChild u₁) := by
        intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
        rcases hz with rfl | rfl
        · exact Finset.mem_filter.mpr ⟨hv1S, rfl⟩
        · exact Finset.mem_filter.mpr ⟨hv2S, hceq.symm⟩
      have := Finset.card_le_card hpair; rw [Finset.card_pair hv_ne] at this; exact this
    obtain ⟨_, _, j₁, maj₁, rfl, hpr₁⟩ := K.amm_props hu₁MM
    obtain ⟨_, _, j₂, maj₂, rfl, hpr₂⟩ := K.amm_props hu₂MM
    have hjne : j₂ ≠ j₁ := fun h => hne (congrArg K.gOut h.symm)
    have ha1 := (K.i1a_spec (Finset.mem_filter.mp hu₁MM).2.1).1
    have ha2 := (K.i1a_spec (Finset.mem_filter.mp hu₂MM).2.1).1
    exact out_pair_coord_cannot_force_output_p8 K.Cmat K.hCmat j₂ j₁ hjne
      (K.coordOf (K.leftChild (K.gOut j₁))) (K.coordOf (K.leftChild (K.gOut j₂))) ha1 ha2 ha_ne
      (!maj₁) (!(K.cInOf (K.leftChild (K.gOut j₁)))) (!(K.cInOf (K.leftChild (K.gOut j₂))))
      (if K.cGOf (K.leftChild (K.gOut j₁)) = K.cGOf (K.leftChild (K.gOut j₂)) then !maj₂ else maj₂)
      fun x hx hm1 hxa1 hxa2 => by
        have hw1 := ((hpr₁ x hx).2.1 hxa1).1.mp hm1
        dsimp only at heq; rw [heq] at hw1
        have hiff2 := ((hpr₂ x hx).2.1 hxa2).1
        split_ifs with hcg
        · exact hiff2.mpr (hw1.trans hcg)
        · by_contra hne2
          have hbad := hiff2.mp (bool_not_eq_of_ne_p8 (Ne.symm hne2)).symm
          rw [hw1] at hbad; exact hcg hbad
  have hgood_le : A_good.card ≤ K.U.card :=
    Finset.card_le_card_of_injOn (fun u => K.wOf (K.leftChild u)) (fun u hu => hgood_mem u hu) hgood_inj
  omega

private theorem amn_0a_child_mem {s : ℕ} (K : P8Ctx s) {u y : Fin s} (hu : u ∈ K.A_MN_0A)
    (hy_ch : K.leftChild (K.zMN u) = y ∨ K.rightChild (K.zMN u) = y) :
    y ∈ K.I_2A ∨ y ∈ (K.Z_MN ∪ K.P_NN) ∨ y ∈ K.I_1A ∨ y ∈ K.U := by
  rcases Finset.mem_filter.mp hu with ⟨huMN, hz0A⟩
  obtain ⟨hmS, _, j, cz, majOut, rfl, hamn⟩ := K.amn_spec huMN
  obtain ⟨_, _, _, hyL_lt, hyR_lt, cL, cR, majz, hzsp⟩ := K.i0a_spec hz0A
  set z := K.zMN (K.gOut j); set m := K.mMN (K.gOut j)
  have hm1A := (Finset.mem_sdiff.mp hmS).1
  have ha1 : 1 ≤ (K.coordOf m).val := (K.i1a_spec hm1A).1
  have hcy : ∃ cy : Bool, y.val < z.val ∧ ∀ xb : Fin 513 → Bool,
      K.P.trace xb (.gate y) = cy → K.P.trace xb (.gate z) = majz := by
    rcases hy_ch with hL | hR
    · exact ⟨cL, hL ▸ hyL_lt, fun xb hyc => (i0_ctrl_p8 hzsp).1 xb (by rwa [hL])⟩
    · exact ⟨cR, hR ▸ hyR_lt, fun xb hyc => (i0_ctrl_p8 hzsp).2 xb (by rwa [hR])⟩
  obtain ⟨cy, hy_lt_z, hcy⟩ := hcy
  have hz_lt_u : z.val < (K.gOut j).val := by
    rcases (Finset.mem_filter.mp huMN).2 with ⟨hL, _⟩ | ⟨hL, _⟩
    · have hR := (K.aout_children_gates (K.gOut j) (Finset.mem_filter.mp huMN).1).2.1
      have hlt : (K.rightChild (K.gOut j)).val < (K.gOut j).val := by
        have h := K.P.lines_right_lt (K.gOut j); rw [hR] at h; exact h
      simpa [z, zMN, hL] using hlt
    · have hLe := (K.aout_children_gates (K.gOut j) (Finset.mem_filter.mp huMN).1).1
      have hlt : (K.leftChild (K.gOut j)).val < (K.gOut j).val := by
        have h := K.P.lines_left_lt (K.gOut j); rw [hLe] at h; exact h
      simpa [z, zMN, hL] using hlt
  have hkill_val : ∀ (xb : Fin 513 → Bool), K.P.trace xb (.gate y) = cy → K.P.trace xb (.gate z) = majz := hcy
  rcases K.gate_partition y with hyO | hy2L | hyFL | hy2A | hyZP | hy1A | hyU
  · exfalso; rw [K.hO_eq] at hyO; rcases Finset.mem_image.mp hyO with ⟨j', _, hy_eq⟩
    have hjne : j ≠ j' := by rintro rfl; rw [← hy_eq] at hy_lt_z; omega
    by_cases hmz : majz = cz
    · obtain ⟨k, hlo, hhi, hk1, hk2⟩ := all4_output_pair_p8 j j' hjne (!majOut) (xor (K.neg j') cy)
      have hne0 := zmod_ne_zero_of_unique_range_p8 hlo hhi
      have htr' := K.htrace_out _ hne0 j'
      rw [hy_eq, exact_b2_eval_at_unique_p8 K.Cmat K.hCmat hlo hhi j', hk2] at htr'
      have hyc : K.P.trace (encodeSecpPoint ((k : ZMod Secp256k1.n) • Secp256k1.gen)) (.gate y) = cy := by
        rw [htr']; cases K.neg j' <;> cases cy <;> rfl
      have hf := (hamn _ hne0).1 ((hkill_val _ hyc).trans hmz)
      rw [exact_b2_eval_at_unique_p8 K.Cmat K.hCmat hlo hhi j, hk1] at hf; cases majOut <;> cases hf
    · have hmz' : majz = !cz := by cases majz <;> cases cz <;> simp_all
      exact out_coord_cannot_force_output_p8 K.Cmat K.hCmat j j' hjne (K.coordOf m) ha1
        (xor (K.neg j') cy) (K.cInOf m) (!majOut) fun x hx hj' hxa =>
        (hamn x hx).2.2.1 hxa ((hkill_val _ (by have htr := K.htrace_out x hx j'; rw [hy_eq, hj'] at htr; rw [htr]; cases K.neg j' <;> cases cy <;> rfl)).trans hmz')
  · exfalso; obtain ⟨b, c, c0, hb1, hc1, hbc, _, _, hev⟩ := K.i2l_spec hy2L
    by_cases hmz : majz = cz
    · exact pair_coord_cannot_force_output_p8 K.Cmat K.hCmat j b c hb1 hc1 hbc false (xor c0 cy) majOut
        fun x hx hxb hxc => (hamn x hx).1 ((hkill_val _ (by rw [hev, hxb, hxc]; cases c0 <;> cases cy <;> rfl)).trans hmz)
    · have hmz' : majz = !cz := by cases majz <;> cases cz <;> simp_all
      let T : Finset (Fin 513) := {K.coordOf m, b, c}
      have hT1 : ∀ d ∈ T, 1 ≤ d.val := fun d hd => by simp only [T, Finset.mem_insert, Finset.mem_singleton] at hd; rcases hd with rfl | rfl | rfl <;> assumption
      have hT4 : T.card ≤ 4 := le_trans (Finset.card_insert_le _ _) (by have := Finset.card_le_two (a := b) (b := c); omega)
      by_cases hba : b = K.coordOf m
      · let f : Fin 513 → Bool := fun d => if d = K.coordOf m then K.cInOf m else xor c0 (xor (K.cInOf m) cy)
        exact finset4_513_cannot_force_output_p8 K.Cmat K.hCmat j T hT1 hT4 f (!majOut) fun x hx hm => by
          have hxa : encodeSecpPoint (x • Secp256k1.gen) (K.coordOf m) = K.cInOf m := by simpa [f] using hm (K.coordOf m) (by simp [T])
          have hxc : encodeSecpPoint (x • Secp256k1.gen) c = xor c0 (xor (K.cInOf m) cy) := by
            have hca : c ≠ K.coordOf m := fun h => hbc (hba.trans h.symm)
            simpa [f, hca] using hm c (by simp [T])
          exact (hamn x hx).2.2.1 hxa ((hkill_val _ (by rw [hev, hba, hxa, hxc]; cases c0 <;> cases K.cInOf m <;> cases cy <;> rfl)).trans hmz')
      · let f : Fin 513 → Bool := fun d => if d = b then xor c0 (xor (if c = K.coordOf m then K.cInOf m else false) cy) else if d = K.coordOf m then K.cInOf m else false
        exact finset4_513_cannot_force_output_p8 K.Cmat K.hCmat j T hT1 hT4 f (!majOut) fun x hx hm => by
          have hxa : encodeSecpPoint (x • Secp256k1.gen) (K.coordOf m) = K.cInOf m := by simpa [f, Ne.symm hba] using hm (K.coordOf m) (by simp [T])
          have hxb : encodeSecpPoint (x • Secp256k1.gen) b = xor c0 (xor (if c = K.coordOf m then K.cInOf m else false) cy) := by simpa [f] using hm b (by simp [T])
          have hxc : encodeSecpPoint (x • Secp256k1.gen) c = if c = K.coordOf m then K.cInOf m else false := by
            have hcb : c ≠ b := Ne.symm hbc; simpa [f, hcb] using hm c (by simp [T])
          exact (hamn x hx).2.2.1 hxa ((hkill_val _ (by rw [hev, hxb, hxc]; cases c0 <;> cases (if c = K.coordOf m then K.cInOf m else false) <;> cases cy <;> rfl)).trans hmz')
  · exfalso; rcases Finset.mem_image.mp hyFL with ⟨u', hu', hlc⟩
    obtain ⟨j', v', d, c', rfl, hd1, hlr', hev'⟩ := K.out_direct.2 u' hu'
    have hv'_eq : v' = y := by
      have h1 : K.lmixChild (K.gOut j') = v' := by rcases hlr' with ⟨p, q⟩ | ⟨p, q⟩ <;> simp [lmixChild, p, q]
      rw [← h1, hlc]
    subst hv'_eq
    have hjne : j ≠ j' := by
      rintro rfl; have ha := (Finset.mem_filter.mp (Finset.mem_filter.mp huMN).1).2
      have hl := (Finset.mem_filter.mp hu').2.1; unfold isAndTypeB2Op at ha; simp [hl] at ha
    by_cases hmz : majz = cz
    · exact out_coord_cannot_force_output_p8 K.Cmat K.hCmat j j' hjne d hd1 (xor c' cy) false majOut
        fun x hx hj' hxd => by
          have hval := hev' x hx; rw [hj', hxd] at hval
          have hyc : K.P.trace (encodeSecpPoint (x • Secp256k1.gen)) (.gate v') = cy := by
            have hs := xor_solve_p8 hval; rw [hs]; cases c' <;> cases cy <;> decide
          exact (hamn x hx).1 ((hkill_val _ hyc).trans hmz)
    · have hmz' : majz = !cz := by cases majz <;> cases cz <;> simp_all
      let T : Finset (Fin 513) := {K.coordOf m, d}
      let f : Fin 513 → Bool := fun t => if t = K.coordOf m then K.cInOf m else false
      have hT1 : ∀ t ∈ T, 1 ≤ t.val := fun t ht => by simp only [T, Finset.mem_insert, Finset.mem_singleton] at ht; rcases ht with rfl | rfl <;> assumption
      have hT3 : T.card ≤ 3 := le_trans Finset.card_le_two (by decide)
      exact pair_out_finset3_cannot_force_output_p8 K.Cmat K.hCmat j j' hjne T hT1 hT3 f (xor c' (xor cy (f d))) (!majOut)
        fun x hx hj' hm => by
          have hxa : encodeSecpPoint (x • Secp256k1.gen) (K.coordOf m) = K.cInOf m := by simpa [f] using hm (K.coordOf m) (by simp [T])
          have hxd : encodeSecpPoint (x • Secp256k1.gen) d = f d := hm d (by simp [T])
          have hval := hev' x hx; rw [hj', hxd] at hval
          have hyc : K.P.trace (encodeSecpPoint (x • Secp256k1.gen)) (.gate v') = cy := by
            have hs := xor_solve_p8 hval
            rw [hs]; cases c' <;> cases cy <;> cases f d <;> decide
          exact (hamn x hx).2.2.1 hxa ((hkill_val _ hyc).trans hmz')
  · exact Or.inl hy2A
  · exact Or.inr (Or.inl hyZP)
  · exact Or.inr (Or.inr (Or.inl hy1A))
  · exact Or.inr (Or.inr (Or.inr hyU))

private theorem amn_0a_i2a_child {s : ℕ} (K : P8Ctx s) {u y : Fin s} (hu : u ∈ K.A_MN_0A)
    {j : Fin 256} {cz majOut cy majz : Bool} (hj : u = K.gOut j)
    (hamn : ∀ x : ZMod Secp256k1.n, x ≠ 0 →
      (K.P.trace (encodeSecpPoint (x • Secp256k1.gen)) (.gate (K.zMN u)) = cz → K.Cmat.eval (encodeSecpPoint (x • Secp256k1.gen)) j = majOut) ∧
      (encodeSecpPoint (x • Secp256k1.gen) (K.coordOf (K.mMN u)) = K.cInOf (K.mMN u) →
        K.P.trace (encodeSecpPoint (x • Secp256k1.gen)) (.gate (K.zMN u)) = !cz → K.Cmat.eval (encodeSecpPoint (x • Secp256k1.gen)) j = !majOut))
    (hy_ctrl : ∀ xb : Fin 513 → Bool, K.P.trace xb (.gate y) = cy → K.P.trace xb (.gate (K.zMN u)) = majz)
    (hy2A : y ∈ K.I_2A) :
    majz = !cz ∧
    (∀ xb : Fin 513 → Bool, xb (K.coordOf (K.mMN u)) = K.cInOf (K.mMN u) → K.P.trace xb (.gate y) = !cy) ∧
    (∃ (d : Fin 513) (cd : Bool), 1 ≤ d.val ∧ d ≠ K.coordOf (K.mMN u) ∧
      ∀ xb : Fin 513 → Bool, xb d = cd → K.P.trace xb (.gate y) = !cy) := by
  have hm1A := (Finset.mem_sdiff.mp (K.amn_spec (Finset.mem_filter.mp hu).1).1).1
  have ha1 : 1 ≤ (K.coordOf (K.mMN u)).val := (K.i1a_spec hm1A).1
  obtain ⟨b, c, cb, cc, majy, hb1, hc1, hbc, _, _, hspy, hcb, hcc⟩ := K.i2a_spec hy2A
  have hmz_ne : majz = !cz := by
    by_contra hne; have heq : majz = cz := by cases majz <;> cases cz <;> simp_all
    obtain ⟨vb, vc, hv⟩ : ∃ vb vc : Bool, ∀ xb : Fin 513 → Bool, xb b = vb → xb c = vc → K.P.trace xb (.gate y) = cy := by
      by_cases hmy : majy = cy
      · exact ⟨cb, false, fun xb h1 _ => (hcb xb h1).trans hmy⟩
      · have hmy' : (!majy) = cy := by cases majy <;> cases cy <;> simp_all
        exact ⟨!cb, !cc, fun xb h1 h2 => ((hspy xb).mpr ⟨h1, h2⟩).trans hmy'⟩
    exact pair_coord_cannot_force_output_p8 K.Cmat K.hCmat j b c hb1 hc1 hbc vb vc majOut
      fun x hx h1 h2 => (hamn x hx).1 ((hy_ctrl _ (hv _ h1 h2)).trans heq)
  have hmy_ne : majy = !cy := by
    by_contra hne; have heq : majy = cy := by cases majy <;> cases cy <;> simp_all
    by_cases hba : b = K.coordOf (K.mMN u)
    · have hca : c ≠ K.coordOf (K.mMN u) := fun h => hbc (hba.trans h.symm)
      exact pair_coord_cannot_force_output_p8 K.Cmat K.hCmat j (K.coordOf (K.mMN u)) c ha1 hc1 (Ne.symm hca)
        (K.cInOf (K.mMN u)) cc (!majOut) fun x hx hxa hxc => (hamn x hx).2 hxa ((hy_ctrl _ ((hcc _ hxc).trans heq)).trans hmz_ne)
    · exact pair_coord_cannot_force_output_p8 K.Cmat K.hCmat j (K.coordOf (K.mMN u)) b ha1 hb1 (Ne.symm hba)
        (K.cInOf (K.mMN u)) cb (!majOut) fun x hx hxa hxb => (hamn x hx).2 hxa ((hy_ctrl _ ((hcb _ hxb).trans heq)).trans hmz_ne)
  have hcy_min : ∀ xb : Fin 513 → Bool, xb b = !cb → xb c = !cc → K.P.trace xb (.gate y) = cy := fun xb h1 h2 => by
    have h := (hspy xb).mpr ⟨h1, h2⟩; rw [hmy_ne, Bool.not_not] at h; exact h
  have hmatch : (b = K.coordOf (K.mMN u) ∧ cb = K.cInOf (K.mMN u)) ∨
                (c = K.coordOf (K.mMN u) ∧ cc = K.cInOf (K.mMN u)) := by
    by_contra hnot; push Not at hnot
    let T : Finset (Fin 513) := {K.coordOf (K.mMN u), b, c}
    have hT1 : ∀ d ∈ T, 1 ≤ d.val := fun d hd => by simp only [T, Finset.mem_insert, Finset.mem_singleton] at hd; rcases hd with rfl | rfl | rfl <;> assumption
    have hT4 : T.card ≤ 4 := le_trans (Finset.card_insert_le _ _) (by have := Finset.card_le_two (a := b) (b := c); omega)
    let f : Fin 513 → Bool := fun d => if d = b then !cb else if d = c then !cc else K.cInOf (K.mMN u)
    have hfa : f (K.coordOf (K.mMN u)) = K.cInOf (K.mMN u) := by
      dsimp only [f]; split_ifs with h1 h2
      · have hne := hnot.1 h1.symm; cases hcb1 : cb <;> cases hc1 : K.cInOf (K.mMN u) <;> simp_all
      · have hne := hnot.2 h2.symm; cases hcc1 : cc <;> cases hc1 : K.cInOf (K.mMN u) <;> simp_all
      · rfl
    exact finset4_513_cannot_force_output_p8 K.Cmat K.hCmat j T hT1 hT4 f (!majOut) fun x hx hm =>
      (hamn x hx).2 (by rw [← hfa]; exact hm _ (by simp [T]))
        ((hy_ctrl _ (hcy_min _ (by simpa [f] using hm b (by simp [T])) (by simpa [f, Ne.symm hbc] using hm c (by simp [T])))).trans hmz_ne)
  rcases hmatch with ⟨hba, hcba⟩ | ⟨hca, hcca⟩
  · refine ⟨hmz_ne, fun xb hxa => (hcb xb (by rw [hba, hcba]; exact hxa)).trans hmy_ne,
      c, cc, hc1, fun h => hbc (hba.trans h.symm), fun xb hxc => (hcc xb hxc).trans hmy_ne⟩
  · refine ⟨hmz_ne, fun xb hxa => (hcc xb (by rw [hca, hcca]; exact hxa)).trans hmy_ne,
      b, cb, hb1, fun h => hbc (h.trans hca.symm), fun xb hxb => (hcb xb hxb).trans hmy_ne⟩

private theorem amn_0a_pzr_child {s : ℕ} (K : P8Ctx s) {u y : Fin s} (hu : u ∈ K.A_MN_0A)
    (hy_ch : K.leftChild (K.zMN u) = y ∨ K.rightChild (K.zMN u) = y)
    {j : Fin 256} {cz majOut cy majz : Bool} (hj : u = K.gOut j)
    (hamn : ∀ x : ZMod Secp256k1.n, x ≠ 0 →
      (K.P.trace (encodeSecpPoint (x • Secp256k1.gen)) (.gate (K.zMN u)) = cz → K.Cmat.eval (encodeSecpPoint (x • Secp256k1.gen)) j = majOut) ∧
      (encodeSecpPoint (x • Secp256k1.gen) (K.coordOf (K.mMN u)) = K.cInOf (K.mMN u) →
        K.P.trace (encodeSecpPoint (x • Secp256k1.gen)) (.gate (K.zMN u)) = !cz → K.Cmat.eval (encodeSecpPoint (x • Secp256k1.gen)) j = !majOut))
    (hy_ctrl : ∀ xb : Fin 513 → Bool, K.P.trace xb (.gate y) = cy → K.P.trace xb (.gate (K.zMN u)) = majz)
    (hyZP : y ∈ K.Z_MN ∪ K.P_NN) :
    ∀ {u' : Fin s} {j' : Fin 256} {cy' maj' : Bool},
      u' = K.gOut j' → (K.leftChild u' = y ∨ K.rightChild u' = y) →
      (∀ x : ZMod Secp256k1.n, x ≠ 0 → K.Cmat.eval (encodeSecpPoint (x • Secp256k1.gen)) j' = !maj' →
        K.P.trace (encodeSecpPoint (x • Secp256k1.gen)) (.gate y) = !cy') →
      u' ≠ u ∧ cy' = cy := by
  have huMN := (Finset.mem_filter.mp hu).1
  have hz0A := (Finset.mem_filter.mp hu).2
  have hm1A := (Finset.mem_sdiff.mp (K.amn_spec huMN).1).1
  have ha1 : 1 ≤ (K.coordOf (K.mMN u)).val := (K.i1a_spec hm1A).1
  obtain ⟨_, _, _, hyL_lt, hyR_lt, _⟩ := K.i0a_spec hz0A
  have hy_lt_z : y.val < (K.zMN u).val := by rcases hy_ch with h | h <;> [exact h ▸ hyL_lt; exact h ▸ hyR_lt]
  have hy_not_1A : y ∉ K.I_1A := by
    have hyN : y ∈ K.I_non1A := by
      rcases Finset.mem_union.mp hyZP with hZ | hP
      · exact (Finset.mem_sdiff.mp (K.c5_pnn.2.1 hZ)).1
      · exact (Finset.mem_sdiff.mp (K.c5_pnn.2.2.1 hP)).1
    intro h1A; rcases Finset.mem_union.mp hyN with h1L | h0
    · have ha := (Finset.mem_filter.mp h1A).2.2; unfold isAndTypeB2Op at ha
      simp [(Finset.mem_filter.mp h1L).2.2] at ha
    · have h1 := (Finset.mem_filter.mp h1A).2.1; have h0' := (Finset.mem_filter.mp h0).2; omega
  intro u' j' cy' maj' hj' hread hsp'
  have hne : u' ≠ u := by
    rintro rfl; rcases (Finset.mem_filter.mp huMN).2 with ⟨hL, _⟩ | ⟨_, hR⟩
    · rcases hread with h1 | h2
      · exact hy_not_1A (h1 ▸ hL)
      · have hz : K.zMN u' = K.rightChild u' := by simp [zMN, hL]
        rw [hz, h2] at hy_lt_z; exact lt_irrefl _ hy_lt_z
    · rcases hread with h1 | h2
      · have hLn : K.leftChild u' ∉ K.I_1A := (Finset.mem_filter.mp huMN).2.elim (fun h => absurd hR h.2) (fun h => h.1)
        have hz : K.zMN u' = K.leftChild u' := by simp [zMN, hLn]
        rw [hz, h1] at hy_lt_z; exact lt_irrefl _ hy_lt_z
      · exact hy_not_1A (h2 ▸ hR)
  have hjne : j ≠ j' := fun h => hne (by rw [hj, hj', h])
  refine ⟨hne, ?_⟩
  by_contra hne_c; have hnot : (!cy') = cy := bool_not_eq_of_ne_p8 hne_c
  by_cases hmz : majz = cz
  · obtain ⟨k, hlo, hhi, hk1, hk2⟩ := all4_output_pair_p8 j j' hjne (!majOut) (!maj')
    have hne0 := zmod_ne_zero_of_unique_range_p8 hlo hhi
    have hyc := (hsp' _ hne0 (by rw [exact_b2_eval_at_unique_p8 K.Cmat K.hCmat hlo hhi j', hk2])).trans hnot
    have hf := (hamn _ hne0).1 ((hy_ctrl _ hyc).trans hmz)
    rw [exact_b2_eval_at_unique_p8 K.Cmat K.hCmat hlo hhi j, hk1] at hf; cases majOut <;> cases hf
  · have hmz' : majz = !cz := by cases majz <;> cases cz <;> simp_all
    exact out_coord_cannot_force_output_p8 K.Cmat K.hCmat j j' hjne (K.coordOf (K.mMN u)) ha1
      (!maj') (K.cInOf (K.mMN u)) (!majOut) fun x hx hj'v hxa =>
      (hamn x hx).2 hxa ((hy_ctrl _ ((hsp' x hx hj'v).trans hnot)).trans hmz')

private theorem amn_0a_i1a_child {s : ℕ} (K : P8Ctx s) {u y : Fin s} (hu : u ∈ K.A_MN_0A)
    {j : Fin 256} {cz majOut cy majz : Bool} (hj : u = K.gOut j)
    (hamn : ∀ x : ZMod Secp256k1.n, x ≠ 0 →
      (K.P.trace (encodeSecpPoint (x • Secp256k1.gen)) (.gate (K.zMN u)) = cz → K.Cmat.eval (encodeSecpPoint (x • Secp256k1.gen)) j = majOut) ∧
      (encodeSecpPoint (x • Secp256k1.gen) (K.coordOf (K.mMN u)) = K.cInOf (K.mMN u) →
        K.P.trace (encodeSecpPoint (x • Secp256k1.gen)) (.gate (K.zMN u)) = !cz → K.Cmat.eval (encodeSecpPoint (x • Secp256k1.gen)) j = !majOut))
    (hy_ctrl : ∀ xb : Fin 513 → Bool, K.P.trace xb (.gate y) = cy → K.P.trace xb (.gate (K.zMN u)) = majz)
    (hy1A : y ∈ K.I_1A) :
    (majz = cz → K.majOf y = !cy ∧ y ∉ K.L_MM ∪ K.R_MM) ∧
    (majz = !cz → K.majOf y = cy →
      K.coordOf y = K.coordOf (K.mMN u) ∧ K.cInOf y = !(K.cInOf (K.mMN u)) ∧ y ∉ K.L_MM ∪ K.R_MM) ∧
    (majz = !cz → K.majOf y = !cy → y ∈ K.L_MM ∪ K.R_MM →
      K.coordOf y = K.coordOf (K.mMN u) ∧ K.cInOf y = K.cInOf (K.mMN u)) := by
  have huMN := (Finset.mem_filter.mp hu).1
  have hmS := (K.amn_spec huMN).1; have hm1A := (Finset.mem_sdiff.mp hmS).1
  have ha1 : 1 ≤ (K.coordOf (K.mMN u)).val := (K.i1a_spec hm1A).1
  have hy_a1 : 1 ≤ (K.coordOf y).val := (K.i1a_spec hy1A).1
  have hne_MM : ∀ uM ∈ K.A_MM, uM ≠ u := by
    intro uM huM heq; subst heq
    have hMM := (Finset.mem_filter.mp huM).2
    rcases (Finset.mem_filter.mp huMN).2 with ⟨_, hRn⟩ | ⟨hLn, _⟩ <;> [exact hRn hMM.2; exact hLn hMM.1]
  refine ⟨fun hmz => ?_, fun hmz hmy => ?_, fun hmz hmy hMM => ?_⟩
  · have hmy : K.majOf y = !cy := by
      by_contra hne; have heq : K.majOf y = cy := by cases hm1 : K.majOf y <;> cases hcy1 : cy <;> simp_all
      exact single_coord_cannot_force_output_p8 K.Cmat K.hCmat j (K.coordOf y) hy_a1 (K.cInOf y) majOut
        fun x hx hxy => (hamn x hx).1 ((hy_ctrl _ ((K.i1a_ctrl_in hy1A _ hxy).trans heq)).trans hmz)
    refine ⟨hmy, fun hMM => ?_⟩
    obtain ⟨_, uM, jM, majM, huM, rfl, hM⟩ := K.lmm_rmm_ctrl hMM
    have hjne : j ≠ jM := fun h => hne_MM _ huM (by rw [hj, h])
    have hcm : (!(K.majOf y)) = cy := by rw [hmy, Bool.not_not]
    exact out_coord_cannot_force_output_p8 K.Cmat K.hCmat j jM hjne (K.coordOf y) hy_a1 majM (!(K.cInOf y)) majOut
      fun x hx hmM hxy => (hamn x hx).1 ((hy_ctrl _ (((hM x hx).2 hxy hmM).trans hcm)).trans hmz)
  · have hcp : K.coordOf y = K.coordOf (K.mMN u) ∧ K.cInOf y = !(K.cInOf (K.mMN u)) := by
      by_cases hceq : K.coordOf y = K.coordOf (K.mMN u)
      · refine ⟨hceq, ?_⟩; by_contra hne
        have hpeq : K.cInOf y = K.cInOf (K.mMN u) := by cases p1 : K.cInOf y <;> cases p2 : K.cInOf (K.mMN u) <;> simp_all
        exact single_coord_cannot_force_output_p8 K.Cmat K.hCmat j (K.coordOf (K.mMN u)) ha1 (K.cInOf (K.mMN u)) (!majOut)
          fun x hx hxa => (hamn x hx).2 hxa ((hy_ctrl _ ((K.i1a_ctrl_in hy1A _ (by rw [hceq, hpeq]; exact hxa)).trans hmy)).trans hmz)
      · exfalso
        exact pair_coord_cannot_force_output_p8 K.Cmat K.hCmat j (K.coordOf (K.mMN u)) (K.coordOf y) ha1 hy_a1
          (Ne.symm hceq) (K.cInOf (K.mMN u)) (K.cInOf y) (!majOut)
          fun x hx hxa hxy => (hamn x hx).2 hxa ((hy_ctrl _ ((K.i1a_ctrl_in hy1A _ hxy).trans hmy)).trans hmz)
    refine ⟨hcp.1, hcp.2, fun hMM => ?_⟩
    obtain ⟨_, uM, jM, majM, huM, rfl, hM⟩ := K.lmm_rmm_ctrl hMM
    have hjne : j ≠ jM := fun h => hne_MM _ huM (by rw [hj, h])
    exact out_coord_cannot_force_output_p8 K.Cmat K.hCmat j jM hjne (K.coordOf (K.mMN u)) ha1 (!majM) (K.cInOf (K.mMN u)) (!majOut)
      fun x hx hmM hxa => (hamn x hx).2 hxa ((hy_ctrl _ (((hM x hx).1 hmM).trans hmy)).trans hmz)
  · obtain ⟨_, uM, jM, majM, huM, rfl, hM⟩ := K.lmm_rmm_ctrl hMM
    have hjne : j ≠ jM := fun h => hne_MM _ huM (by rw [hj, h])
    have hcm : (!(K.majOf y)) = cy := by rw [hmy, Bool.not_not]
    by_cases hceq : K.coordOf y = K.coordOf (K.mMN u)
    · refine ⟨hceq, ?_⟩; by_contra hne
      have hpeq : (!(K.cInOf y)) = K.cInOf (K.mMN u) := by cases p1 : K.cInOf y <;> cases p2 : K.cInOf (K.mMN u) <;> simp_all
      exact out_coord_cannot_force_output_p8 K.Cmat K.hCmat j jM hjne (K.coordOf (K.mMN u)) ha1 majM (K.cInOf (K.mMN u)) (!majOut)
        fun x hx hmM hxa => (hamn x hx).2 hxa ((hy_ctrl _ (((hM x hx).2 (by rw [hceq, hpeq]; exact hxa) hmM).trans hcm)).trans hmz)
    · exfalso
      exact out_pair_coord_cannot_force_output_p8 K.Cmat K.hCmat j jM hjne (K.coordOf (K.mMN u)) (K.coordOf y) ha1 hy_a1
        (Ne.symm hceq) majM (K.cInOf (K.mMN u)) (!(K.cInOf y)) (!majOut)
        fun x hx hmM hxa hxy => (hamn x hx).2 hxa ((hy_ctrl _ (((hM x hx).2 hxy hmM).trans hcm)).trans hmz)

private theorem amn_0a_same_pair_opp_m {s : ℕ} (K : P8Ctx s) {u₁ u₂ : Fin s}
    (hu₁ : u₁ ∈ K.A_MN_0A) (hu₂ : u₂ ∈ K.A_MN_0A) (hne : u₁ ≠ u₂)
    (hsame : minMaxPairP8 (K.leftChild (K.zMN u₁)) (K.rightChild (K.zMN u₁)) =
             minMaxPairP8 (K.leftChild (K.zMN u₂)) (K.rightChild (K.zMN u₂))) :
    K.coordOf (K.mMN u₁) = K.coordOf (K.mMN u₂) ∧
    K.cInOf (K.mMN u₁) = !(K.cInOf (K.mMN u₂)) := by
  rcases Finset.mem_filter.mp hu₁ with ⟨hu₁MN, hz₁0A⟩
  rcases Finset.mem_filter.mp hu₂ with ⟨hu₂MN, hz₂0A⟩
  obtain ⟨hm₁S, _, j₁, cz₁, maj₁, rfl, hamn₁⟩ := K.amn_spec hu₁MN
  obtain ⟨hm₂S, _, j₂, cz₂, maj₂, rfl, hamn₂⟩ := K.amn_spec hu₂MN
  have hjne : j₁ ≠ j₂ := fun h => hne (congrArg K.gOut h)
  have hz₁sp := K.i0a_spec hz₁0A; have hz₂sp := K.i0a_spec hz₂0A
  have hand₁ := (Finset.mem_filter.mp hz₁0A).2.2; have hand₂ := (Finset.mem_filter.mp hz₂0A).2.2
  have hch₂ : ((K.P.lines (K.zMN (K.gOut j₂))).left = .gate (K.leftChild (K.zMN (K.gOut j₁))) ∧
               (K.P.lines (K.zMN (K.gOut j₂))).right = .gate (K.rightChild (K.zMN (K.gOut j₁)))) ∨
              ((K.P.lines (K.zMN (K.gOut j₂))).left = .gate (K.rightChild (K.zMN (K.gOut j₁))) ∧
               (K.P.lines (K.zMN (K.gOut j₂))).right = .gate (K.leftChild (K.zMN (K.gOut j₁)))) := by
    rcases minMaxPairP8_eq_iff hsame with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact Or.inl ⟨by rw [hz₂sp.1, h1], by rw [hz₂sp.2.1, h2]⟩
    · exact Or.inr ⟨by rw [hz₂sp.1, h2], by rw [hz₂sp.2.1, h1]⟩
  obtain ⟨b₁, b₂, hforb⟩ := two_andType_forbid_pair_trace_p8 K.P hand₁ hand₂ (Or.inl ⟨hz₁sp.1, hz₁sp.2.1⟩) hch₂
  have ha₁ : 1 ≤ (K.coordOf (K.mMN (K.gOut j₁))).val := (K.i1a_spec (Finset.mem_sdiff.mp hm₁S).1).1
  have ha₂ : 1 ≤ (K.coordOf (K.mMN (K.gOut j₂))).val := (K.i1a_spec (Finset.mem_sdiff.mp hm₂S).1).1
  by_cases hb1 : b₁ = cz₁
  · by_cases hb2 : b₂ = cz₂
    · by_cases hceq : K.coordOf (K.mMN (K.gOut j₁)) = K.coordOf (K.mMN (K.gOut j₂))
      · refine ⟨hceq, ?_⟩; by_contra hne_p
        have hpeq : K.cInOf (K.mMN (K.gOut j₁)) = K.cInOf (K.mMN (K.gOut j₂)) := bool_eq_of_ne_not_p8 hne_p
        exact out_coord_cannot_force_output_p8 K.Cmat K.hCmat j₁ j₂ hjne
          (K.coordOf (K.mMN (K.gOut j₁))) ha₁ maj₂ (K.cInOf (K.mMN (K.gOut j₁))) (!maj₁) fun x hx hm2 hxa => by
          by_contra hnm1
          have hm1 : K.Cmat.eval (encodeSecpPoint (x • Secp256k1.gen)) j₁ = maj₁ := bool_eq_of_ne_not_p8 hnm1
          exact hforb _ ⟨((hamn₁ x hx).2.2.2 hxa hm1).trans hb1.symm,
            ((hamn₂ x hx).2.2.2 (by rw [← hceq, ← hpeq]; exact hxa) hm2).trans hb2.symm⟩
      · exfalso
        exact out_pair_coord_cannot_force_output_p8 K.Cmat K.hCmat j₁ j₂ hjne
          (K.coordOf (K.mMN (K.gOut j₁))) (K.coordOf (K.mMN (K.gOut j₂))) ha₁ ha₂ hceq
          maj₂ (K.cInOf (K.mMN (K.gOut j₁))) (K.cInOf (K.mMN (K.gOut j₂))) (!maj₁) fun x hx hm2 hxa1 hxa2 => by
          by_contra hnm1
          have hm1 : K.Cmat.eval (encodeSecpPoint (x • Secp256k1.gen)) j₁ = maj₁ := bool_eq_of_ne_not_p8 hnm1
          exact hforb _ ⟨((hamn₁ x hx).2.2.2 hxa1 hm1).trans hb1.symm, ((hamn₂ x hx).2.2.2 hxa2 hm2).trans hb2.symm⟩
    · exfalso; have hb2' : b₂ = !cz₂ := bool_eq_not_of_ne_p8 hb2
      exact out_coord_cannot_force_output_p8 K.Cmat K.hCmat j₁ j₂ hjne
        (K.coordOf (K.mMN (K.gOut j₁))) ha₁ (!maj₂) (K.cInOf (K.mMN (K.gOut j₁))) (!maj₁) fun x hx hm2 hxa => by
        by_contra hnm1
        have hm1 : K.Cmat.eval (encodeSecpPoint (x • Secp256k1.gen)) j₁ = maj₁ := bool_eq_of_ne_not_p8 hnm1
        exact hforb _ ⟨((hamn₁ x hx).2.2.2 hxa hm1).trans hb1.symm, ((hamn₂ x hx).2.1 hm2).trans hb2'.symm⟩
  · exfalso; have hb1' : b₁ = !cz₁ := bool_eq_not_of_ne_p8 hb1
    by_cases hb2 : b₂ = cz₂
    · exact out_coord_cannot_force_output_p8 K.Cmat K.hCmat j₂ j₁ (Ne.symm hjne)
        (K.coordOf (K.mMN (K.gOut j₂))) ha₂ (!maj₁) (K.cInOf (K.mMN (K.gOut j₂))) (!maj₂) fun x hx hm1 hxa => by
        by_contra hnm2
        have hm2 : K.Cmat.eval (encodeSecpPoint (x • Secp256k1.gen)) j₂ = maj₂ := bool_eq_of_ne_not_p8 hnm2
        exact hforb _ ⟨((hamn₁ x hx).2.1 hm1).trans hb1'.symm, ((hamn₂ x hx).2.2.2 hxa hm2).trans hb2.symm⟩
    · have hb2' : b₂ = !cz₂ := bool_eq_not_of_ne_p8 hb2
      obtain ⟨k, hlo, hhi, hk1, hk2⟩ := all4_output_pair_p8 j₁ j₂ hjne (!maj₁) (!maj₂)
      have hne0 := zmod_ne_zero_of_unique_range_p8 hlo hhi
      exact hforb _ ⟨((hamn₁ _ hne0).2.1 (by rw [exact_b2_eval_at_unique_p8 K.Cmat K.hCmat hlo hhi j₁, hk1])).trans hb1'.symm,
        ((hamn₂ _ hne0).2.1 (by rw [exact_b2_eval_at_unique_p8 K.Cmat K.hCmat hlo hhi j₂, hk2])).trans hb2'.symm⟩

private theorem ann_hi_hub_unique {s : ℕ} (K : P8Ctx s) {u w : Fin s} (hu : u ∈ K.A_NN_hi)
    (hwH : w ∈ K.H) (hread : K.leftChild u = w ∨ K.rightChild u = w) : K.hubNN u = w := by
  rcases K.ann_star.2.2 u hu with ⟨hL, _, hRnH, _⟩ | ⟨hR, _, hLnH, _⟩
  · dsimp only [hubNN]; split_ifs
    rcases hread with h | h
    · exact h
    · exact absurd (h ▸ hwH) hRnH
  · dsimp only [hubNN]; split_ifs
    rcases hread with h | h
    · exact absurd (h ▸ hwH) hLnH
    · exact h

private theorem ann_0a_same_pair_hub2 {s : ℕ} (K : P8Ctx s) {u₁ u₂ : Fin s}
    (hu₁ : u₁ ∈ K.A_NN_hi_0A) (hu₂ : u₂ ∈ K.A_NN_hi_0A) (hne : u₁ ≠ u₂)
    (hsame : minMaxPairP8 (K.leftChild (K.leafNN u₁)) (K.rightChild (K.leafNN u₁)) =
             minMaxPairP8 (K.leftChild (K.leafNN u₂)) (K.rightChild (K.leafNN u₂))) :
    K.hubNN u₁ = K.hubNN u₂ ∧ K.degNN (K.hubNN u₁) = 2 := by
  rcases Finset.mem_filter.mp hu₁ with ⟨hu₁hi, hz₁0A⟩
  rcases Finset.mem_filter.mp hu₂ with ⟨hu₂hi, hz₂0A⟩
  obtain ⟨hh₁H, _, _, _, j₁, ch₁, cz₁, maj₁, rfl, hpair₁, hsib₁, ⟨us₁, hus₁, hus₁_ne, hus₁_rd⟩⟩ := K.ann_hi_spec hu₁hi
  obtain ⟨hh₂H, _, _, _, j₂, ch₂, cz₂, maj₂, rfl, hpair₂, hsib₂, ⟨us₂, hus₂, hus₂_ne, hus₂_rd⟩⟩ := K.ann_hi_spec hu₂hi
  have hjne : j₁ ≠ j₂ := fun h => hne (congrArg K.gOut h)
  have hz₁sp := K.i0a_spec hz₁0A; have hz₂sp := K.i0a_spec hz₂0A
  have hand₁ := (Finset.mem_filter.mp hz₁0A).2.2; have hand₂ := (Finset.mem_filter.mp hz₂0A).2.2
  have hch₂ : ((K.P.lines (K.leafNN (K.gOut j₂))).left = .gate (K.leftChild (K.leafNN (K.gOut j₁))) ∧
               (K.P.lines (K.leafNN (K.gOut j₂))).right = .gate (K.rightChild (K.leafNN (K.gOut j₁)))) ∨
              ((K.P.lines (K.leafNN (K.gOut j₂))).left = .gate (K.rightChild (K.leafNN (K.gOut j₁))) ∧
               (K.P.lines (K.leafNN (K.gOut j₂))).right = .gate (K.leftChild (K.leafNN (K.gOut j₁)))) := by
    rcases minMaxPairP8_eq_iff hsame with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact Or.inl ⟨by rw [hz₂sp.1, h1], by rw [hz₂sp.2.1, h2]⟩
    · exact Or.inr ⟨by rw [hz₂sp.1, h2], by rw [hz₂sp.2.1, h1]⟩
  obtain ⟨b₁, b₂, hforb⟩ := two_andType_forbid_pair_trace_p8 K.P hand₁ hand₂ (Or.inl ⟨hz₁sp.1, hz₁sp.2.1⟩) hch₂
  -- Case (!cz₁, !cz₂) always dead by all4:
  by_cases hboth_neg : b₁ = !cz₁ ∧ b₂ = !cz₂
  · exfalso; obtain ⟨k, hlo, hhi, hk1, hk2⟩ := all4_output_pair_p8 j₁ j₂ hjne (!maj₁) (!maj₂)
    have hne0 := zmod_ne_zero_of_unique_range_p8 hlo hhi
    exact hforb _ ⟨(((hpair₁ _ hne0).1.mp (by rw [exact_b2_eval_at_unique_p8 K.Cmat K.hCmat hlo hhi j₁, hk1])).2).trans hboth_neg.1.symm,
      (((hpair₂ _ hne0).1.mp (by rw [exact_b2_eval_at_unique_p8 K.Cmat K.hCmat hlo hhi j₂, hk2])).2).trans hboth_neg.2.symm⟩
  by_cases hhub_eq : K.hubNN (K.gOut j₁) = K.hubNN (K.gOut j₂)
  · have hch_eq : ch₁ = ch₂ := K.hub_same_ctrl (Finset.mem_filter.mp (Finset.mem_sdiff.mp hu₁hi).1).1
      (Finset.mem_filter.mp (Finset.mem_sdiff.mp hu₂hi).1).1 hne rfl rfl (fun x hx => (hpair₁ x hx).2.1)
      (fun x hx hm => by rw [hhub_eq]; exact ((hpair₂ x hx).1.mp hm).1)
    by_cases hb1 : b₁ = !cz₁
    · exfalso; have hb2 : b₂ = cz₂ := bool_eq_of_ne_not_p8 fun h => hboth_neg ⟨hb1, h⟩
      obtain ⟨k, hlo, hhi, hk1, hk2⟩ := all4_output_pair_p8 j₁ j₂ hjne (!maj₁) maj₂
      have hne0 := zmod_ne_zero_of_unique_range_p8 hlo hhi
      have ⟨hh1v, hz1v⟩ := (hpair₁ _ hne0).1.mp (by rw [exact_b2_eval_at_unique_p8 K.Cmat K.hCmat hlo hhi j₁, hk1])
      have hz2v : K.P.trace (encodeSecpPoint ((k : ZMod Secp256k1.n) • Secp256k1.gen)) (.gate (K.leafNN (K.gOut j₂))) = cz₂ := by
        by_contra hne_z; have hz2n := bool_eq_not_of_ne_p8 hne_z
        have hbad := (hpair₂ _ hne0).1.mpr ⟨by rw [← hhub_eq, ← hch_eq]; exact hh1v, hz2n⟩
        rw [exact_b2_eval_at_unique_p8 K.Cmat K.hCmat hlo hhi j₂, hk2] at hbad; cases maj₂ <;> cases hbad
      exact hforb _ ⟨hz1v.trans hb1.symm, hz2v.trans hb2.symm⟩
    · by_cases hb2 : b₂ = !cz₂
      · exfalso; have hb1' : b₁ = cz₁ := bool_eq_of_ne_not_p8 hb1
        obtain ⟨k, hlo, hhi, hk1, hk2⟩ := all4_output_pair_p8 j₁ j₂ hjne maj₁ (!maj₂)
        have hne0 := zmod_ne_zero_of_unique_range_p8 hlo hhi
        have ⟨hh2v, hz2v⟩ := (hpair₂ _ hne0).1.mp (by rw [exact_b2_eval_at_unique_p8 K.Cmat K.hCmat hlo hhi j₂, hk2])
        have hz1v : K.P.trace (encodeSecpPoint ((k : ZMod Secp256k1.n) • Secp256k1.gen)) (.gate (K.leafNN (K.gOut j₁))) = cz₁ := by
          by_contra hne_z; have hz1n := bool_eq_not_of_ne_p8 hne_z
          have hbad := (hpair₁ _ hne0).1.mpr ⟨by rw [hhub_eq, hch_eq]; exact hh2v, hz1n⟩
          rw [exact_b2_eval_at_unique_p8 K.Cmat K.hCmat hlo hhi j₁, hk1] at hbad; cases maj₁ <;> cases hbad
        exact hforb _ ⟨hz1v.trans hb1'.symm, hz2v.trans hb2.symm⟩
      · have hb1' : b₁ = cz₁ := bool_eq_of_ne_not_p8 hb1
        have hb2' : b₂ = cz₂ := bool_eq_of_ne_not_p8 hb2
        have hdeg_ge2 : 2 ≤ K.degNN (K.hubNN (K.gOut j₁)) := (Finset.mem_filter.mp hh₁H).2
        refine ⟨hhub_eq, ?_⟩; by_contra hne2
        have hdeg_ge3 : 3 ≤ K.degNN (K.hubNN (K.gOut j₁)) := by omega
        let F := K.A_NN.filter fun w => K.leftChild w = K.hubNN (K.gOut j₁) ∨ K.rightChild w = K.hubNN (K.gOut j₁)
        have hpos : 0 < ((F.erase (K.gOut j₁)).erase (K.gOut j₂)).card := by
          have h1 := Finset.card_erase_le (s := F) (a := K.gOut j₁)
          have h2 := Finset.card_erase_le (s := F.erase (K.gOut j₁)) (a := K.gOut j₂)
          have hcard1 : F.card - 1 ≤ (F.erase (K.gOut j₁)).card := Finset.pred_card_le_card_erase
          have hcard2 : (F.erase (K.gOut j₁)).card - 1 ≤ ((F.erase (K.gOut j₁)).erase (K.gOut j₂)).card := Finset.pred_card_le_card_erase
          unfold F degNN at *; omega
        obtain ⟨u₃, hu₃⟩ := Finset.card_pos.mp hpos
        rw [Finset.mem_erase, Finset.mem_erase, Finset.mem_filter] at hu₃
        obtain ⟨hu₃_ne2, hu₃_ne1, hu₃NN, hu₃_rd⟩ := hu₃
        obtain ⟨j₃, maj₃, rfl, hj31, hsp31⟩ := hsib₁ u₃ hu₃NN hu₃_ne1 hu₃_rd
        have hj32 : j₃ ≠ j₂ := fun h => hu₃_ne2 (congrArg K.gOut h)
        obtain ⟨k, hlo, hhi, hk1, hk2, hk3⟩ := all8_output_triple_p8 j₁ j₂ j₃ hjne (Ne.symm hj31) (Ne.symm hj32) maj₁ maj₂ (!maj₃)
        have hne0 := zmod_ne_zero_of_unique_range_p8 hlo hhi
        have hk3v : K.Cmat.eval (encodeSecpPoint ((k : ZMod Secp256k1.n) • Secp256k1.gen)) j₃ = !maj₃ := by
          rw [exact_b2_eval_at_unique_p8 K.Cmat K.hCmat hlo hhi j₃, hk3]
        have hz1v := (hsp31 _ hne0).2.2 hk3v (by rw [exact_b2_eval_at_unique_p8 K.Cmat K.hCmat hlo hhi j₁, hk1])
        have hh1v := (hsp31 _ hne0).1 hk3v
        have hz2v : K.P.trace (encodeSecpPoint ((k : ZMod Secp256k1.n) • Secp256k1.gen)) (.gate (K.leafNN (K.gOut j₂))) = cz₂ := by
          by_contra hne_z; have hz2n := (bool_not_eq_of_ne_p8 (Ne.symm hne_z)).symm
          have hbad := (hpair₂ _ hne0).1.mpr ⟨by rw [← hhub_eq, ← hch_eq]; exact hh1v, hz2n⟩
          rw [exact_b2_eval_at_unique_p8 K.Cmat K.hCmat hlo hhi j₂, hk2] at hbad; cases maj₂ <;> cases hbad
        exact hforb _ ⟨hz1v.trans hb1'.symm, hz2v.trans hb2'.symm⟩
  · exfalso
    obtain ⟨js₁, majs₁, rfl, hjs1_1, hsp1⟩ := hsib₁ us₁ hus₁ hus₁_ne hus₁_rd
    obtain ⟨js₂, majs₂, rfl, hjs2_2, hsp2⟩ := hsib₂ us₂ hus₂ hus₂_ne hus₂_rd
    have hnot_eq12 : K.gOut js₁ ≠ K.gOut j₂ := fun h => hhub_eq (K.ann_hi_hub_unique hu₂hi hh₁H (h ▸ hus₁_rd)).symm
    have hnot_eq21 : K.gOut js₂ ≠ K.gOut j₁ := fun h => hhub_eq (K.ann_hi_hub_unique hu₁hi hh₂H (h ▸ hus₂_rd))
    have hnot_eqs : K.gOut js₁ ≠ K.gOut js₂ := by
      intro heq
      have h1hi : K.gOut js₁ ∈ K.A_NN_hi := Finset.mem_sdiff.mpr ⟨hus₁, fun hI => by
        have hd := (Finset.mem_filter.mp hI).2; have h2 := (Finset.mem_filter.mp hh₁H).2
        rcases hus₁_rd with h | h <;> [rw [h] at hd; rw [h] at hd] <;> omega⟩
      have he1 := K.ann_hi_hub_unique h1hi hh₁H hus₁_rd
      have he2 := K.ann_hi_hub_unique h1hi hh₂H (heq ▸ hus₂_rd)
      exact hhub_eq (he1.symm.trans he2)
    have hj_s1_2 : js₁ ≠ j₂ := fun h => hnot_eq12 (congrArg K.gOut h)
    have hj_s2_1 : js₂ ≠ j₁ := fun h => hnot_eq21 (congrArg K.gOut h)
    have hj_s1_s2 : js₁ ≠ js₂ := fun h => hnot_eqs (congrArg K.gOut h)
    let J : Finset (Fin 256) := {j₁, js₁, j₂, js₂}
    let f : Fin 256 → Bool := fun j =>
      if j = j₁ then (if b₁ = cz₁ then maj₁ else !maj₁)
      else if j = js₁ then !majs₁
      else if j = j₂ then (if b₂ = cz₂ then maj₂ else !maj₂)
      else !majs₂
    exact all_k_outputs_forbid_p8 K.Cmat K.hCmat J (card_insert4_le_10_p8 j₁ js₁ j₂ js₂) f fun x hx hf => by
      have hf1 : K.Cmat.eval (encodeSecpPoint (x • Secp256k1.gen)) j₁ = (if b₁ = cz₁ then maj₁ else !maj₁) := by
        simpa [f] using hf j₁ (by simp [J])
      have hfs1 : K.Cmat.eval (encodeSecpPoint (x • Secp256k1.gen)) js₁ = !majs₁ := by
        simpa [f, hjs1_1] using hf js₁ (by simp [J])
      have hf2 : K.Cmat.eval (encodeSecpPoint (x • Secp256k1.gen)) j₂ = (if b₂ = cz₂ then maj₂ else !maj₂) := by
        simpa [f, Ne.symm hjne, Ne.symm hj_s1_2] using hf j₂ (by simp [J])
      have hfs2 : K.Cmat.eval (encodeSecpPoint (x • Secp256k1.gen)) js₂ = !majs₂ := by
        simpa [f, hj_s2_1, Ne.symm hj_s1_s2, hjs2_2] using hf js₂ (by simp [J])
      have hz1 : K.P.trace (encodeSecpPoint (x • Secp256k1.gen)) (.gate (K.leafNN (K.gOut j₁))) = b₁ := by
        by_cases hb1 : b₁ = cz₁
        · simp only [hb1, ↓reduceIte] at hf1; exact ((hsp1 x hx).2.2 hfs1 hf1).trans hb1.symm
        · have hb1' : b₁ = !cz₁ := bool_eq_not_of_ne_p8 hb1
          simp only [hb1, ↓reduceIte] at hf1; exact (((hpair₁ x hx).1.mp hf1).2).trans hb1'.symm
      have hz2 : K.P.trace (encodeSecpPoint (x • Secp256k1.gen)) (.gate (K.leafNN (K.gOut j₂))) = b₂ := by
        by_cases hb2 : b₂ = cz₂
        · simp only [hb2, ↓reduceIte] at hf2; exact ((hsp2 x hx).2.2 hfs2 hf2).trans hb2.symm
        · have hb2' : b₂ = !cz₂ := bool_eq_not_of_ne_p8 hb2
          simp only [hb2, ↓reduceIte] at hf2; exact (((hpair₂ x hx).1.mp hf2).2).trans hb2'.symm
      exact hforb _ ⟨hz1, hz2⟩

private theorem amn_ann_same_pair_false {s : ℕ} (K : P8Ctx s) {u₁ u₂ : Fin s}
    (hu₁ : u₁ ∈ K.A_MN_0A) (hu₂ : u₂ ∈ K.A_NN_hi_0A)
    (hsame : minMaxPairP8 (K.leftChild (K.zMN u₁)) (K.rightChild (K.zMN u₁)) =
             minMaxPairP8 (K.leftChild (K.leafNN u₂)) (K.rightChild (K.leafNN u₂))) : False := by
  rcases Finset.mem_filter.mp hu₁ with ⟨hu₁MN, hz₁0A⟩
  rcases Finset.mem_filter.mp hu₂ with ⟨hu₂hi, hz₂0A⟩
  obtain ⟨hm₁S, _, j₁, cz₁, maj₁, rfl, hamn₁⟩ := K.amn_spec hu₁MN
  obtain ⟨_, _, _, _, j₂, _, cz₂, maj₂, rfl, hpair₂, hsib₂, ⟨us₂, hus₂, hus₂_ne, hus₂_rd⟩⟩ := K.ann_hi_spec hu₂hi
  obtain ⟨js₂, majs₂, rfl, hjs2_2, hsp2⟩ := hsib₂ us₂ hus₂ hus₂_ne hus₂_rd
  have hMN_ne_NN : ∀ w ∈ K.A_NN, w ≠ K.gOut j₁ := by
    intro w hw heq; subst heq
    have hNN := (Finset.mem_filter.mp hw).2
    rcases (Finset.mem_filter.mp hu₁MN).2 with ⟨hL, _⟩ | ⟨_, hR⟩ <;> [exact hNN.1 hL; exact hNN.2 hR]
  have hj12 : j₁ ≠ j₂ := fun h => hMN_ne_NN (K.gOut j₂) (Finset.mem_sdiff.mp hu₂hi).1 (congrArg K.gOut h.symm)
  have hj1s : j₁ ≠ js₂ := fun h => hMN_ne_NN (K.gOut js₂) hus₂ (congrArg K.gOut h.symm)
  have hz₁sp := K.i0a_spec hz₁0A; have hz₂sp := K.i0a_spec hz₂0A
  have hand₁ := (Finset.mem_filter.mp hz₁0A).2.2; have hand₂ := (Finset.mem_filter.mp hz₂0A).2.2
  have hch₂ : ((K.P.lines (K.leafNN (K.gOut j₂))).left = .gate (K.leftChild (K.zMN (K.gOut j₁))) ∧
               (K.P.lines (K.leafNN (K.gOut j₂))).right = .gate (K.rightChild (K.zMN (K.gOut j₁)))) ∨
              ((K.P.lines (K.leafNN (K.gOut j₂))).left = .gate (K.rightChild (K.zMN (K.gOut j₁))) ∧
               (K.P.lines (K.leafNN (K.gOut j₂))).right = .gate (K.leftChild (K.zMN (K.gOut j₁)))) := by
    rcases minMaxPairP8_eq_iff hsame with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact Or.inl ⟨by rw [hz₂sp.1, h1], by rw [hz₂sp.2.1, h2]⟩
    · exact Or.inr ⟨by rw [hz₂sp.1, h2], by rw [hz₂sp.2.1, h1]⟩
  obtain ⟨b₁, b₂, hforb⟩ := two_andType_forbid_pair_trace_p8 K.P hand₁ hand₂ (Or.inl ⟨hz₁sp.1, hz₁sp.2.1⟩) hch₂
  have ha₁ : 1 ≤ (K.coordOf (K.mMN (K.gOut j₁))).val := (K.i1a_spec (Finset.mem_sdiff.mp hm₁S).1).1
  by_cases hb1 : b₁ = cz₁
  · by_cases hb2 : b₂ = cz₂
    · exact two_out_coord_cannot_force_output_p8 K.Cmat K.hCmat j₁ j₂ js₂ hj12 hj1s (Ne.symm hjs2_2)
        (K.coordOf (K.mMN (K.gOut j₁))) ha₁ maj₂ (!majs₂) (K.cInOf (K.mMN (K.gOut j₁))) (!maj₁)
        fun x hx hm2 hms2 hxa => by
          by_contra hnm1
          have hm1 : K.Cmat.eval (encodeSecpPoint (x • Secp256k1.gen)) j₁ = maj₁ := bool_eq_of_ne_not_p8 hnm1
          exact hforb _ ⟨((hamn₁ x hx).2.2.2 hxa hm1).trans hb1.symm, ((hsp2 x hx).2.2 hms2 hm2).trans hb2.symm⟩
    · have hb2' : b₂ = !cz₂ := bool_eq_not_of_ne_p8 hb2
      exact out_coord_cannot_force_output_p8 K.Cmat K.hCmat j₁ j₂ hj12
        (K.coordOf (K.mMN (K.gOut j₁))) ha₁ (!maj₂) (K.cInOf (K.mMN (K.gOut j₁))) (!maj₁)
        fun x hx hm2 hxa => by
          by_contra hnm1
          have hm1 : K.Cmat.eval (encodeSecpPoint (x • Secp256k1.gen)) j₁ = maj₁ := bool_eq_of_ne_not_p8 hnm1
          exact hforb _ ⟨((hamn₁ x hx).2.2.2 hxa hm1).trans hb1.symm, (((hpair₂ x hx).1.mp hm2).2).trans hb2'.symm⟩
  · have hb1' : b₁ = !cz₁ := bool_eq_not_of_ne_p8 hb1
    by_cases hb2 : b₂ = cz₂
    · obtain ⟨k, hlo, hhi, hk1, hk2, hk3⟩ := all8_output_triple_p8 j₁ j₂ js₂ hj12 hj1s (Ne.symm hjs2_2) (!maj₁) maj₂ (!majs₂)
      have hne0 := zmod_ne_zero_of_unique_range_p8 hlo hhi
      exact hforb _ ⟨((hamn₁ _ hne0).2.1 (by rw [exact_b2_eval_at_unique_p8 K.Cmat K.hCmat hlo hhi j₁, hk1])).trans hb1'.symm,
        ((hsp2 _ hne0).2.2 (by rw [exact_b2_eval_at_unique_p8 K.Cmat K.hCmat hlo hhi js₂, hk3])
          (by rw [exact_b2_eval_at_unique_p8 K.Cmat K.hCmat hlo hhi j₂, hk2])).trans hb2.symm⟩
    · have hb2' : b₂ = !cz₂ := bool_eq_not_of_ne_p8 hb2
      obtain ⟨k, hlo, hhi, hk1, hk2⟩ := all4_output_pair_p8 j₁ j₂ hj12 (!maj₁) (!maj₂)
      have hne0 := zmod_ne_zero_of_unique_range_p8 hlo hhi
      exact hforb _ ⟨((hamn₁ _ hne0).2.1 (by rw [exact_b2_eval_at_unique_p8 K.Cmat K.hCmat hlo hhi j₁, hk1])).trans hb1'.symm,
        (((hpair₂ _ hne0).1.mp (by rw [exact_b2_eval_at_unique_p8 K.Cmat K.hCmat hlo hhi j₂, hk2])).2).trans hb2'.symm⟩

private theorem ann_0a_pair_card_le {s : ℕ} (K : P8Ctx s) (S : Finset (Fin s)) (T : Finset (Fin s × Fin s))
    (hS : S ⊆ K.A_NN_hi_0A)
    (hmem : ∀ u ∈ S, minMaxPairP8 (K.leftChild (K.leafNN u)) (K.rightChild (K.leafNN u)) ∈ T) :
    S.card ≤ T.card + K.H.card ∧
    ∀ p ∈ T, (S.filter fun u => minMaxPairP8 (K.leftChild (K.leafNN u)) (K.rightChild (K.leafNN u)) = p).card ≤ 2 := by
  let key : Fin s → Fin s × Fin s := fun u => minMaxPairP8 (K.leftChild (K.leafNN u)) (K.rightChild (K.leafNN u))
  have hfib_le2 : ∀ p ∈ T, (S.filter fun u => key u = p).card ≤ 2 := by
    intro p _; by_contra hgt
    have h3 : 3 ≤ (S.filter fun u => key u = p).card := by omega
    obtain ⟨u₁, hu₁, u₂, hu₂, u₃, hu₃, h12, h13, h23⟩ := Finset.two_lt_card.mp (by omega : 2 < (S.filter fun u => key u = p).card)
    rcases Finset.mem_filter.mp hu₁ with ⟨h1S, hk1⟩
    rcases Finset.mem_filter.mp hu₂ with ⟨h2S, hk2⟩
    rcases Finset.mem_filter.mp hu₃ with ⟨h3S, hk3⟩
    have ⟨hh12, hd12⟩ := K.ann_0a_same_pair_hub2 (hS h1S) (hS h2S) h12 (hk1.trans hk2.symm)
    have ⟨hh13, _⟩ := K.ann_0a_same_pair_hub2 (hS h1S) (hS h3S) h13 (hk1.trans hk3.symm)
    have hsub3 : ({u₁, u₂, u₃} : Finset (Fin s)) ⊆
        K.A_NN.filter fun w => K.leftChild w = K.hubNN u₁ ∨ K.rightChild w = K.hubNN u₁ := by
      intro w hw; simp only [Finset.mem_insert, Finset.mem_singleton] at hw
      have hread_hub : ∀ v ∈ S, K.hubNN v = K.hubNN u₁ →
          v ∈ K.A_NN ∧ (K.leftChild v = K.hubNN u₁ ∨ K.rightChild v = K.hubNN u₁) := by
        intro v hv hhv
        have hvhi := (Finset.mem_filter.mp (hS hv)).1
        refine ⟨(Finset.mem_sdiff.mp hvhi).1, ?_⟩
        rw [← hhv]; rcases K.ann_star.2.2 v hvhi with ⟨hL, _, _, _⟩ | ⟨_, _, hLn, _⟩
        · dsimp only [hubNN]; split_ifs; exact Or.inl rfl
        · dsimp only [hubNN]; split_ifs; exact Or.inr rfl
      rcases hw with rfl | rfl | rfl
      · exact Finset.mem_filter.mpr (hread_hub _ h1S rfl)
      · exact Finset.mem_filter.mpr (hread_hub _ h2S hh12.symm)
      · exact Finset.mem_filter.mpr (hread_hub _ h3S hh13.symm)
    have hcard3 : ({u₁, u₂, u₃} : Finset (Fin s)).card = 3 := by
      rw [Finset.card_insert_of_notMem (by simp [h12, h13]), Finset.card_pair h23]
    have hle := Finset.card_le_card hsub3; rw [hcard3] at hle; unfold degNN at hd12; omega
  let S_hi := S.filter fun u => ∃ v ∈ S, v < u ∧ key v = key u
  let S_lo := S \ S_hi
  have hpart : S.card = S_lo.card + S_hi.card := by
    have h : S_lo.card + S_hi.card = S.card := Finset.card_sdiff_add_card_eq_card (Finset.filter_subset _ _); omega
  have hlo_inj : Set.InjOn key S_lo := by
    intro u₁ hu₁ u₂ hu₂ heq; by_contra hne
    rcases Finset.mem_sdiff.mp hu₁ with ⟨h1S, h1n⟩; rcases Finset.mem_sdiff.mp hu₂ with ⟨h2S, h2n⟩
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact h2n (Finset.mem_filter.mpr ⟨h2S, u₁, h1S, hlt, heq⟩)
    · exact h1n (Finset.mem_filter.mpr ⟨h1S, u₂, h2S, hgt, heq.symm⟩)
  have hlo_le : S_lo.card ≤ T.card :=
    Finset.card_le_card_of_injOn key (fun u hu => hmem u (Finset.mem_sdiff.mp hu).1) hlo_inj
  have hhi_mem : ∀ u ∈ S_hi, K.hubNN u ∈ K.H := fun u hu =>
    (K.ann_hi_spec (Finset.mem_filter.mp (hS (Finset.mem_filter.mp hu).1)).1).1
  have hhi_inj : Set.InjOn K.hubNN S_hi := by
    intro u₁ hu₁ u₂ hu₂ hheq; by_contra hne
    rcases Finset.mem_filter.mp hu₁ with ⟨h1S, v₁, hv₁S, hv₁lt, hv₁k⟩
    rcases Finset.mem_filter.mp hu₂ with ⟨h2S, v₂, hv₂S, hv₂lt, hv₂k⟩
    have ⟨hh1v, hd1⟩ := K.ann_0a_same_pair_hub2 (hS h1S) (hS hv₁S) (ne_of_gt hv₁lt) hv₁k.symm
    have ⟨hh2v, _⟩ := K.ann_0a_same_pair_hub2 (hS h2S) (hS hv₂S) (ne_of_gt hv₂lt) hv₂k.symm
    have hread : ∀ w ∈ S, K.hubNN w = K.hubNN u₁ →
        w ∈ K.A_NN.filter fun z => K.leftChild z = K.hubNN u₁ ∨ K.rightChild z = K.hubNN u₁ := by
      intro w hw hhw; have hwhi := (Finset.mem_filter.mp (hS hw)).1
      refine Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp hwhi).1, ?_⟩
      rw [← hhw]; rcases K.ann_star.2.2 w hwhi with ⟨hL, _, _, _⟩ | ⟨_, _, hLn, _⟩
      · dsimp only [hubNN]; split_ifs; exact Or.inl rfl
      · dsimp only [hubNN]; split_ifs; exact Or.inr rfl
    have h3 : ∃ w ∈ ({v₁, v₂} : Finset (Fin s)), w ≠ u₁ ∧ w ≠ u₂ := by
      by_cases h1 : v₁ = u₂
      · refine ⟨v₂, by simp, fun heq => lt_asymm hv₁lt (h1 ▸ heq ▸ hv₂lt), ne_of_lt hv₂lt⟩
      · exact ⟨v₁, by simp, ne_of_lt hv₁lt, h1⟩
    obtain ⟨w, hw, hw1, hw2⟩ := h3
    have hw_mem : w ∈ K.A_NN.filter fun z => K.leftChild z = K.hubNN u₁ ∨ K.rightChild z = K.hubNN u₁ := by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hw
      rcases hw with rfl | rfl
      · exact hread _ hv₁S hh1v.symm
      · exact hread _ hv₂S (hh2v.symm.trans hheq.symm)
    have hsub3 : ({u₁, u₂, w} : Finset (Fin s)) ⊆
        K.A_NN.filter fun z => K.leftChild z = K.hubNN u₁ ∨ K.rightChild z = K.hubNN u₁ := by
      intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with rfl | rfl | rfl
      · exact hread _ h1S rfl
      · exact hread _ h2S hheq.symm
      · exact hw_mem
    have hcard3 : ({u₁, u₂, w} : Finset (Fin s)).card = 3 := by
      rw [Finset.card_insert_of_notMem (by simp [hne, Ne.symm hw1]), Finset.card_pair (Ne.symm hw2)]
    have hle := Finset.card_le_card hsub3; rw [hcard3] at hle; unfold degNN at hd1; omega
  have hhi_le : S_hi.card ≤ K.H.card := Finset.card_le_card_of_injOn K.hubNN (fun u hu => hhi_mem u hu) hhi_inj
  exact ⟨by omega, hfib_le2⟩

private theorem z4_l00_bound {s : ℕ} (K : P8Ctx s) :
    K.Z_4.card + K.L_00.card ≤
      if K.R_1 = 0 then K.U.card * (K.U.card - 1) / 2 + K.H.card else K.U.card * (K.U.card - 1) := by
  let P_U : Finset (Fin s × Fin s) := (K.U ×ˢ K.U).filter fun p => p.1 < p.2
  have hPU_card : P_U.card = K.U.card * (K.U.card - 1) / 2 := fin_lt_pairs_card_p8 K.U
  let kZ : Fin s → Fin s × Fin s := fun u => minMaxPairP8 (K.leftChild (K.zMN u)) (K.rightChild (K.zMN u))
  let kL : Fin s → Fin s × Fin s := fun u => minMaxPairP8 (K.leftChild (K.leafNN u)) (K.rightChild (K.leafNN u))
  have hkZ_mem : ∀ u ∈ K.Z_4, kZ u ∈ P_U := fun u hu => by
    rcases Finset.mem_filter.mp hu with ⟨hu0A, hLU, hRU⟩
    exact minMaxPairP8_mem hLU hRU (K.i0a_spec (Finset.mem_filter.mp hu0A).2).2.2.1
  have hkL_mem : ∀ u ∈ K.L_00, kL u ∈ P_U := fun u hu => by
    rcases Finset.mem_filter.mp hu with ⟨hu0A, hLU, hRU⟩
    exact minMaxPairP8_mem hLU hRU (K.i0a_spec (Finset.mem_filter.mp hu0A).2).2.2.1
  let TZ := K.Z_4.image kZ
  let TL := K.L_00.image kL
  have hdisj_T : Disjoint TZ TL := Finset.disjoint_left.mpr fun p hpZ hpL => by
    rcases Finset.mem_image.mp hpZ with ⟨u₁, hu₁, rfl⟩
    rcases Finset.mem_image.mp hpL with ⟨u₂, hu₂, heq⟩
    exact K.amn_ann_same_pair_false (Finset.mem_filter.mp hu₁).1 (Finset.mem_filter.mp hu₂).1 heq.symm
  have hT_sum : TZ.card + TL.card ≤ P_U.card := by
    rw [← Finset.card_union_of_disjoint hdisj_T]
    refine Finset.card_le_card (Finset.union_subset ?_ ?_)
    · intro p hp; rcases Finset.mem_image.mp hp with ⟨u, hu, rfl⟩; exact hkZ_mem u hu
    · intro p hp; rcases Finset.mem_image.mp hp with ⟨u, hu, rfl⟩; exact hkL_mem u hu
  have hZ_fib2 : ∀ p ∈ TZ, (K.Z_4.filter fun u => kZ u = p).card ≤ 2 := by
    intro p _; by_contra hgt
    obtain ⟨u₁, hu₁, u₂, hu₂, u₃, hu₃, h12, h13, h23⟩ := Finset.two_lt_card.mp (by omega : 2 < (K.Z_4.filter fun u => kZ u = p).card)
    rcases Finset.mem_filter.mp hu₁ with ⟨h1Z, hk1⟩
    rcases Finset.mem_filter.mp hu₂ with ⟨h2Z, hk2⟩
    rcases Finset.mem_filter.mp hu₃ with ⟨h3Z, hk3⟩
    have h12p := (K.amn_0a_same_pair_opp_m (Finset.mem_filter.mp h1Z).1 (Finset.mem_filter.mp h2Z).1 h12 (hk1.trans hk2.symm)).2
    have h13p := (K.amn_0a_same_pair_opp_m (Finset.mem_filter.mp h1Z).1 (Finset.mem_filter.mp h3Z).1 h13 (hk1.trans hk3.symm)).2
    have h23p := (K.amn_0a_same_pair_opp_m (Finset.mem_filter.mp h2Z).1 (Finset.mem_filter.mp h3Z).1 h23 (hk2.trans hk3.symm)).2
    rw [h23p, Bool.not_not] at h12p; rw [h13p] at h12p
    cases h3 : K.cInOf (K.mMN u₃) <;> rw [h3] at h12p <;> cases h12p
  have ⟨hL_card_le, hL_fib2⟩ := K.ann_0a_pair_card_le K.L_00 TL (Finset.filter_subset _ _)
    (fun u hu => Finset.mem_image_of_mem kL hu)
  split_ifs with hR0
  · have hle_img : (K.S_1A.image K.coordOf).card ≤ K.S_1A.card := Finset.card_image_le
    have heq_img : (K.S_1A.image K.coordOf).card = K.S_1A.card := by unfold R_1 at hR0; omega
    have hcoord_inj : Set.InjOn K.coordOf K.S_1A := Finset.injOn_of_card_image_eq heq_img
    have hZ_inj : Set.InjOn kZ K.Z_4 := fun u₁ hu₁ u₂ hu₂ heq => by
      by_contra hne
      have ⟨hceq, hpeq⟩ := K.amn_0a_same_pair_opp_m (Finset.mem_filter.mp hu₁).1 (Finset.mem_filter.mp hu₂).1 hne heq
      have hm1S := (K.amn_spec (Finset.mem_filter.mp (Finset.mem_filter.mp hu₁).1).1).1
      have hm2S := (K.amn_spec (Finset.mem_filter.mp (Finset.mem_filter.mp hu₂).1).1).1
      have hmeq : K.mMN u₁ = K.mMN u₂ := hcoord_inj hm1S hm2S hceq
      rw [hmeq] at hpeq; cases hc : K.cInOf (K.mMN u₂) <;> rw [hc] at hpeq <;> cases hpeq
    have hZ_eq : K.Z_4.card = TZ.card := (Finset.card_image_of_injOn hZ_inj).symm
    omega
  · have hZ_le : K.Z_4.card ≤ 2 * TZ.card :=
      card_le_mul_of_fiber_le_p8 K.Z_4 TZ kZ 2 (fun u hu => Finset.mem_image_of_mem kZ hu) hZ_fib2
    have hL_le : K.L_00.card ≤ 2 * TL.card :=
      card_le_mul_of_fiber_le_p8 K.L_00 TL kL 2 (fun u hu => Finset.mem_image_of_mem kL hu) hL_fib2
    have h2div : 2 * (K.U.card * (K.U.card - 1) / 2) ≤ K.U.card * (K.U.card - 1) := Nat.mul_div_le _ 2
    omega

private theorem i0a_spec_canon {s : ℕ} (K : P8Ctx s) {z : Fin s} (hz : z ∈ K.I_0A) :
    let t := andTypeTripleP8 (K.P.lines z).op
    (K.P.lines z).left = .gate (K.leftChild z) ∧ (K.P.lines z).right = .gate (K.rightChild z) ∧
    K.leftChild z ≠ K.rightChild z ∧ (K.leftChild z).val < z.val ∧ (K.rightChild z).val < z.val ∧
    (∀ xb : Fin 513 → Bool,
      K.P.trace xb (.gate z) = !t.2.2 ↔
        (K.P.trace xb (.gate (K.leftChild z)) = !t.1 ∧ K.P.trace xb (.gate (K.rightChild z)) = !t.2.1)) := by
  rcases (Finset.mem_filter.mp hz).2 with ⟨_, hand⟩
  obtain ⟨hL, hR, hne, hltL, hltR, _⟩ := K.i0a_spec hz
  refine ⟨hL, hR, hne, hltL, hltR, fun xb => ?_⟩
  rw [B2Program.trace_gate, K.P.eval_eq_lines, hL, hR]; exact andTypeTripleP8_spec hand _ _

private theorem amn_0a_no_both_non1a {s : ℕ} (K : P8Ctx s) {u : Fin s} (hu : u ∈ K.A_MN_0A)
    (hL_ni : K.leftChild (K.zMN u) ∈ K.I_2A ∨ K.leftChild (K.zMN u) ∈ K.Z_MN ∪ K.P_NN)
    (hR_ni : K.rightChild (K.zMN u) ∈ K.I_2A ∨ K.rightChild (K.zMN u) ∈ K.Z_MN ∪ K.P_NN) : False := by
  rcases Finset.mem_filter.mp hu with ⟨huMN, hz0A⟩
  obtain ⟨hmS, _, j, cz, majOut, rfl, hamn⟩ := K.amn_spec huMN
  obtain ⟨hL_eq, hR_eq, _, _, _, cL, cR, majz, hzsp⟩ := K.i0a_spec hz0A
  set z := K.zMN (K.gOut j); set yL := K.leftChild z; set yR := K.rightChild z; set m := K.mMN (K.gOut j)
  have hm1A := (Finset.mem_sdiff.mp hmS).1
  have ha1 : 1 ≤ (K.coordOf m).val := (K.i1a_spec hm1A).1
  have hamn2 : ∀ x : ZMod Secp256k1.n, x ≠ 0 →
      (K.P.trace (encodeSecpPoint (x • Secp256k1.gen)) (.gate z) = cz → K.Cmat.eval (encodeSecpPoint (x • Secp256k1.gen)) j = majOut) ∧
      (encodeSecpPoint (x • Secp256k1.gen) (K.coordOf m) = K.cInOf m →
        K.P.trace (encodeSecpPoint (x • Secp256k1.gen)) (.gate z) = !cz → K.Cmat.eval (encodeSecpPoint (x • Secp256k1.gen)) j = !majOut) :=
    fun x hx => ⟨(hamn x hx).1, (hamn x hx).2.2.1⟩
  rcases hL_ni with hL2A | hLZP <;> rcases hR_ni with hR2A | hRZP
  · obtain ⟨hmz, hL_xa, _⟩ := K.amn_0a_i2a_child hu rfl hamn2 (i0_ctrl_p8 hzsp).1 hL2A
    obtain ⟨_, hR_xa, _⟩ := K.amn_0a_i2a_child hu rfl hamn2 (i0_ctrl_p8 hzsp).2 hR2A
    exact single_coord_cannot_force_output_p8 K.Cmat K.hCmat j (K.coordOf m) ha1 (K.cInOf m) majOut fun x hx hxa =>
      (hamn x hx).1 (by have h := (hzsp _).mpr ⟨hL_xa _ hxa, hR_xa _ hxa⟩; rw [hmz, Bool.not_not] at h; exact h)
  · obtain ⟨hmz, hL_xa, _⟩ := K.amn_0a_i2a_child hu rfl hamn2 (i0_ctrl_p8 hzsp).1 hL2A
    obtain ⟨u', j', cR', maj', _, rfl, hread', hsp'⟩ := K.pzr_ctrl hRZP
    obtain ⟨hne', hcR_eq⟩ := K.amn_0a_pzr_child hu (Or.inr rfl) rfl hamn2 (i0_ctrl_p8 hzsp).2 hRZP rfl hread' (fun x hx => (hsp' x hx).2)
    have hjne : j ≠ j' := fun h => hne' (congrArg K.gOut h.symm)
    exact out_coord_cannot_force_output_p8 K.Cmat K.hCmat j j' hjne (K.coordOf m) ha1 (!maj') (K.cInOf m) majOut fun x hx hm' hxa =>
      (hamn x hx).1 (by have h := (hzsp _).mpr ⟨hL_xa _ hxa, hcR_eq ▸ (hsp' x hx).2 hm'⟩; rw [hmz, Bool.not_not] at h; exact h)
  · obtain ⟨hmz, hR_xa, _⟩ := K.amn_0a_i2a_child hu rfl hamn2 (i0_ctrl_p8 hzsp).2 hR2A
    obtain ⟨u', j', cL', maj', _, rfl, hread', hsp'⟩ := K.pzr_ctrl hLZP
    obtain ⟨hne', hcL_eq⟩ := K.amn_0a_pzr_child hu (Or.inl rfl) rfl hamn2 (i0_ctrl_p8 hzsp).1 hLZP rfl hread' (fun x hx => (hsp' x hx).2)
    have hjne : j ≠ j' := fun h => hne' (congrArg K.gOut h.symm)
    exact out_coord_cannot_force_output_p8 K.Cmat K.hCmat j j' hjne (K.coordOf m) ha1 (!maj') (K.cInOf m) majOut fun x hx hm' hxa =>
      (hamn x hx).1 (by have h := (hzsp _).mpr ⟨hcL_eq ▸ (hsp' x hx).2 hm', hR_xa _ hxa⟩; rw [hmz, Bool.not_not] at h; exact h)
  · obtain ⟨u₁, j₁, cL', maj₁, hu₁A, rfl, hread₁, hsp₁⟩ := K.pzr_ctrl hLZP
    obtain ⟨u₂, j₂, cR', maj₂, hu₂A, rfl, hread₂, hsp₂⟩ := K.pzr_ctrl hRZP
    obtain ⟨hne₁, hcL_eq⟩ := K.amn_0a_pzr_child hu (Or.inl rfl) rfl hamn2 (i0_ctrl_p8 hzsp).1 hLZP rfl hread₁ (fun x hx => (hsp₁ x hx).2)
    obtain ⟨hne₂, hcR_eq⟩ := K.amn_0a_pzr_child hu (Or.inr rfl) rfl hamn2 (i0_ctrl_p8 hzsp).2 hRZP rfl hread₂ (fun x hx => (hsp₂ x hx).2)
    have hj1 : j ≠ j₁ := fun h => hne₁ (congrArg K.gOut h.symm)
    have hj2 : j ≠ j₂ := fun h => hne₂ (congrArg K.gOut h.symm)
    by_cases h12 : j₁ = j₂
    · subst h12
      have hch_u1 : ((K.P.lines (K.gOut j₁)).left = .gate yL ∧ (K.P.lines (K.gOut j₁)).right = .gate yR) ∨
                    ((K.P.lines (K.gOut j₁)).left = .gate yR ∧ (K.P.lines (K.gOut j₁)).right = .gate yL) := by
        obtain ⟨hl1, hr1, _⟩ := K.aout_children_gates (K.gOut j₁) hu₁A
        have hneLR := (K.i0a_spec hz0A).2.2.1
        rcases hread₁ with h1 | h1 <;> rcases hread₂ with h2 | h2
        · exfalso; exact hneLR (h1.symm.trans h2)
        · exact Or.inl ⟨by rw [hl1, h1], by rw [hr1, h2]⟩
        · exact Or.inr ⟨by rw [hl1, h2], by rw [hr1, h1]⟩
        · exfalso; exact hneLR (h1.symm.trans h2)
      obtain ⟨bz, b1, hforb⟩ := two_andType_forbid_pair_trace_p8 K.P (Finset.mem_filter.mp hz0A).2.2 (Finset.mem_filter.mp hu₁A).2
        (Or.inl ⟨hL_eq, hR_eq⟩) hch_u1
      by_cases hbz : bz = cz
      · exact out_coord_cannot_force_output_p8 K.Cmat K.hCmat j j₁ hj1 (K.coordOf m) ha1 (xor (K.neg j₁) b1) (K.cInOf m) (!majOut) fun x hx hj1v hxa => by
          by_contra hnm; have hm := bool_eq_of_ne_not_p8 hnm
          have htr1 := K.htrace_out x hx j₁; rw [hj1v] at htr1
          have hb1v : K.P.trace (encodeSecpPoint (x • Secp256k1.gen)) (.gate (K.gOut j₁)) = b1 := by
            rw [htr1]; cases K.neg j₁ <;> cases b1 <;> rfl
          exact hforb _ ⟨((hamn x hx).2.2.2 hxa hm).trans hbz.symm, hb1v⟩
      · have hbz' : bz = !cz := bool_eq_not_of_ne_p8 hbz
        obtain ⟨k, hlo, hhi, hkj, hkj1⟩ := all4_output_pair_p8 j j₁ hj1 (!majOut) (xor (K.neg j₁) b1)
        have hne0 := zmod_ne_zero_of_unique_range_p8 hlo hhi
        have htr1 := K.htrace_out _ hne0 j₁; rw [exact_b2_eval_at_unique_p8 K.Cmat K.hCmat hlo hhi j₁, hkj1] at htr1
        have hb1v : K.P.trace (encodeSecpPoint ((k : ZMod Secp256k1.n) • Secp256k1.gen)) (.gate (K.gOut j₁)) = b1 := by
          rw [htr1]; cases K.neg j₁ <;> cases b1 <;> rfl
        exact hforb _ ⟨((hamn _ hne0).2.1 (by rw [exact_b2_eval_at_unique_p8 K.Cmat K.hCmat hlo hhi j, hkj])).trans hbz'.symm, hb1v⟩
    · by_cases hmz : majz = cz
      · exact two_out_coord_cannot_force_output_p8 K.Cmat K.hCmat j j₁ j₂ hj1 hj2 h12 (K.coordOf m) ha1 (!maj₁) (!maj₂) (K.cInOf m) (!majOut)
          fun x hx hm1 hm2 hxa => (hamn x hx).2.2.1 hxa (by rw [← hmz]; exact (hzsp _).mpr ⟨hcL_eq ▸ (hsp₁ x hx).2 hm1, hcR_eq ▸ (hsp₂ x hx).2 hm2⟩)
      · have hmz' : majz = !cz := bool_eq_not_of_ne_p8 hmz
        obtain ⟨k, hlo, hhi, hkj, hk1, hk2⟩ := all8_output_triple_p8 j j₁ j₂ hj1 hj2 h12 (!majOut) (!maj₁) (!maj₂)
        have hne0 := zmod_ne_zero_of_unique_range_p8 hlo hhi
        have hz_cz : K.P.trace (encodeSecpPoint ((k : ZMod Secp256k1.n) • Secp256k1.gen)) (.gate z) = cz := by
          have h := (hzsp _).mpr ⟨hcL_eq ▸ (hsp₁ _ hne0).2 (by rw [exact_b2_eval_at_unique_p8 K.Cmat K.hCmat hlo hhi j₁, hk1]),
            hcR_eq ▸ (hsp₂ _ hne0).2 (by rw [exact_b2_eval_at_unique_p8 K.Cmat K.hCmat hlo hhi j₂, hk2])⟩
          rw [hmz', Bool.not_not] at h; exact h
        have hf := (hamn _ hne0).1 hz_cz; rw [exact_b2_eval_at_unique_p8 K.Cmat K.hCmat hlo hhi j, hkj] at hf; cases majOut <;> cases hf

private theorem amn_0a_nonU_pair_classify {s : ℕ} (K : P8Ctx s) {u : Fin s} (hu : u ∈ K.A_MN_0A)
    (hLnU : K.leftChild (K.zMN u) ∉ K.U) (hRnU : K.rightChild (K.zMN u) ∉ K.U) :
    (K.leftChild (K.zMN u) ∈ K.S_1A ∧ K.rightChild (K.zMN u) ∈ K.S_1A ∧
      K.coordOf (K.leftChild (K.zMN u)) = K.coordOf (K.rightChild (K.zMN u))) ∨
    (K.leftChild (K.zMN u) ∈ K.S_1A ∧ K.coordOf (K.leftChild (K.zMN u)) = K.coordOf (K.mMN u) ∧
      K.cInOf (K.leftChild (K.zMN u)) = !(K.cInOf (K.mMN u))) ∨
    (K.rightChild (K.zMN u) ∈ K.S_1A ∧ K.coordOf (K.rightChild (K.zMN u)) = K.coordOf (K.mMN u) ∧
      K.cInOf (K.rightChild (K.zMN u)) = !(K.cInOf (K.mMN u))) := by
  rcases Finset.mem_filter.mp hu with ⟨huMN, hz0A⟩
  obtain ⟨hmS, _, j, cz, majOut, rfl, hamn⟩ := K.amn_spec huMN
  obtain ⟨_, _, _, _, _, cL, cR, majz, hzsp⟩ := K.i0a_spec hz0A
  set z := K.zMN (K.gOut j); set yL := K.leftChild z; set yR := K.rightChild z; set m := K.mMN (K.gOut j)
  have hm1A := (Finset.mem_sdiff.mp hmS).1; have ha1 : 1 ≤ (K.coordOf m).val := (K.i1a_spec hm1A).1
  have hamn2 : ∀ x : ZMod Secp256k1.n, x ≠ 0 →
      (K.P.trace (encodeSecpPoint (x • Secp256k1.gen)) (.gate z) = cz → K.Cmat.eval (encodeSecpPoint (x • Secp256k1.gen)) j = majOut) ∧
      (encodeSecpPoint (x • Secp256k1.gen) (K.coordOf m) = K.cInOf m →
        K.P.trace (encodeSecpPoint (x • Secp256k1.gen)) (.gate z) = !cz → K.Cmat.eval (encodeSecpPoint (x • Secp256k1.gen)) j = !majOut) :=
    fun x hx => ⟨(hamn x hx).1, (hamn x hx).2.2.1⟩
  have h1A_vs_non1A : ∀ (y w : Fin s) (cy cw : Bool),
      (K.leftChild z = w ∨ K.rightChild z = w) →
      (∀ xb, K.P.trace xb (.gate z) = !majz ↔ (K.P.trace xb (.gate y) = !cy ∧ K.P.trace xb (.gate w) = !cw)) →
      y ∈ K.I_1A → (w ∈ K.I_2A ∨ w ∈ K.Z_MN ∪ K.P_NN) →
      y ∈ K.S_1A ∧ K.coordOf y = K.coordOf m ∧ K.cInOf y = !(K.cInOf m) := by
    intro y w cy cw hw_ch hsp_yw hy1A hw_ni
    have hy_a1 : 1 ≤ (K.coordOf y).val := (K.i1a_spec hy1A).1
    have h1a := K.amn_0a_i1a_child hu rfl hamn2 (i0_ctrl_p8 hsp_yw).1 hy1A
    rcases hw_ni with hw2A | hwZP
    · obtain ⟨hmz, hw_xa, d, cd, hd1, hda, hw_xd⟩ := K.amn_0a_i2a_child hu rfl hamn2 (i0_ctrl_p8 hsp_yw).2 hw2A
      by_cases hmy : K.majOf y = cy
      · obtain ⟨hc, hp, hnMM⟩ := h1a.2.1 hmz hmy
        exact ⟨Finset.mem_sdiff.mpr ⟨hy1A, fun hR => hnMM (Finset.mem_union_right _ hR)⟩, hc, hp⟩
      · exfalso; have hmy' : K.majOf y = !cy := bool_eq_not_of_ne_p8 hmy
        by_cases hy_eq_m : K.coordOf y = K.coordOf m ∧ K.cInOf y = !(K.cInOf m)
        · have hyd : K.coordOf y ≠ d := fun h => hda (hy_eq_m.1.symm.trans h).symm
          exact pair_coord_cannot_force_output_p8 K.Cmat K.hCmat j (K.coordOf y) d hy_a1 hd1 hyd (K.cInOf y) cd majOut fun x hx hxy hxd =>
            (hamn x hx).1 (by have h := (hsp_yw _).mpr ⟨(K.i1a_ctrl_in hy1A _ hxy).trans hmy', hw_xd _ hxd⟩; rw [hmz, Bool.not_not] at h; exact h)
        · by_cases hcm : K.coordOf y = K.coordOf m
          · have hpeq : K.cInOf y = K.cInOf m := bool_eq_of_ne_not_p8 fun h => hy_eq_m ⟨hcm, h⟩
            exact single_coord_cannot_force_output_p8 K.Cmat K.hCmat j (K.coordOf m) ha1 (K.cInOf m) majOut fun x hx hxa =>
              (hamn x hx).1 (by have h := (hsp_yw _).mpr ⟨(K.i1a_ctrl_in hy1A _ (by rw [hcm, hpeq]; exact hxa)).trans hmy', hw_xa _ hxa⟩; rw [hmz, Bool.not_not] at h; exact h)
          · exact pair_coord_cannot_force_output_p8 K.Cmat K.hCmat j (K.coordOf y) (K.coordOf m) hy_a1 ha1 hcm (K.cInOf y) (K.cInOf m) majOut fun x hx hxy hxa =>
              (hamn x hx).1 (by have h := (hsp_yw _).mpr ⟨(K.i1a_ctrl_in hy1A _ hxy).trans hmy', hw_xa _ hxa⟩; rw [hmz, Bool.not_not] at h; exact h)
    · obtain ⟨u', j', cw', maj', _, rfl, hread', hsp'⟩ := K.pzr_ctrl hwZP
      obtain ⟨hne', hcw_eq⟩ := K.amn_0a_pzr_child hu hw_ch rfl hamn2 (i0_ctrl_p8 hsp_yw).2 hwZP rfl hread' (fun x hx => (hsp' x hx).2)
      have hjne : j ≠ j' := fun h => hne' (congrArg K.gOut h.symm)
      by_cases hmz : majz = cz
      · obtain ⟨hmy', hnMM⟩ := h1a.1 hmz
        refine ⟨Finset.mem_sdiff.mpr ⟨hy1A, fun hR => hnMM (Finset.mem_union_right _ hR)⟩, ?_⟩
        by_cases hcm : K.coordOf y = K.coordOf m
        · refine ⟨hcm, ?_⟩; by_contra hnp
          have hpeq : K.cInOf y = K.cInOf m := bool_eq_of_ne_not_p8 hnp
          exact out_coord_cannot_force_output_p8 K.Cmat K.hCmat j j' hjne (K.coordOf m) ha1 (!maj') (K.cInOf m) (!majOut) fun x hx hm' hxa =>
            (hamn x hx).2.2.1 hxa (by rw [← hmz]; exact (hsp_yw _).mpr ⟨(K.i1a_ctrl_in hy1A _ (by rw [hcm, hpeq]; exact hxa)).trans hmy', hcw_eq ▸ (hsp' x hx).2 hm'⟩)
        · exfalso
          exact out_pair_coord_cannot_force_output_p8 K.Cmat K.hCmat j j' hjne (K.coordOf y) (K.coordOf m) hy_a1 ha1 hcm (!maj') (K.cInOf y) (K.cInOf m) (!majOut)
            fun x hx hm' hxy hxa => (hamn x hx).2.2.1 hxa (by rw [← hmz]; exact (hsp_yw _).mpr ⟨(K.i1a_ctrl_in hy1A _ hxy).trans hmy', hcw_eq ▸ (hsp' x hx).2 hm'⟩)
      · have hmz' : majz = !cz := bool_eq_not_of_ne_p8 hmz
        by_cases hmy : K.majOf y = cy
        · obtain ⟨hc, hp, hnMM⟩ := h1a.2.1 hmz' hmy
          exact ⟨Finset.mem_sdiff.mpr ⟨hy1A, fun hR => hnMM (Finset.mem_union_right _ hR)⟩, hc, hp⟩
        · exfalso; have hmy' : K.majOf y = !cy := bool_eq_not_of_ne_p8 hmy
          exact out_coord_cannot_force_output_p8 K.Cmat K.hCmat j j' hjne (K.coordOf y) hy_a1 (!maj') (K.cInOf y) majOut fun x hx hm' hxy =>
            (hamn x hx).1 (by have h := (hsp_yw _).mpr ⟨(K.i1a_ctrl_in hy1A _ hxy).trans hmy', hcw_eq ▸ (hsp' x hx).2 hm'⟩; rw [hmz', Bool.not_not] at h; exact h)
  have hL_m := K.amn_0a_child_mem hu (Or.inl rfl)
  have hR_m := K.amn_0a_child_mem hu (Or.inr rfl)
  rcases hL_m with hL2A | hLZP | hL1A | hLU
  · rcases hR_m with hR2A | hRZP | hR1A | hRU
    · exact absurd (K.amn_0a_no_both_non1a hu (Or.inl hL2A) (Or.inl hR2A)) False.elim
    · exact absurd (K.amn_0a_no_both_non1a hu (Or.inl hL2A) (Or.inr hRZP)) False.elim
    · exact Or.inr (Or.inr (h1A_vs_non1A yR yL cR cL (Or.inl rfl) (fun xb => (hzsp xb).trans and_comm) hR1A (Or.inl hL2A)))
    · exact absurd hRU hRnU
  · rcases hR_m with hR2A | hRZP | hR1A | hRU
    · exact absurd (K.amn_0a_no_both_non1a hu (Or.inr hLZP) (Or.inl hR2A)) False.elim
    · exact absurd (K.amn_0a_no_both_non1a hu (Or.inr hLZP) (Or.inr hRZP)) False.elim
    · exact Or.inr (Or.inr (h1A_vs_non1A yR yL cR cL (Or.inl rfl) (fun xb => (hzsp xb).trans and_comm) hR1A (Or.inr hLZP)))
    · exact absurd hRU hRnU
  · rcases hR_m with hR2A | hRZP | hR1A | hRU
    · exact Or.inr (Or.inl (h1A_vs_non1A yL yR cL cR (Or.inr rfl) hzsp hL1A (Or.inl hR2A)))
    · exact Or.inr (Or.inl (h1A_vs_non1A yL yR cL cR (Or.inr rfl) hzsp hL1A (Or.inr hRZP)))
    · -- Both yL, yR ∈ I_1A!
      have h1aL := K.amn_0a_i1a_child hu rfl hamn2 (i0_ctrl_p8 hzsp).1 hL1A
      have h1aR := K.amn_0a_i1a_child hu rfl hamn2 (i0_ctrl_p8 hzsp).2 hR1A
      have hLa1 : 1 ≤ (K.coordOf yL).val := (K.i1a_spec hL1A).1
      have hRa1 : 1 ≤ (K.coordOf yR).val := (K.i1a_spec hR1A).1
      by_cases hmz : majz = cz
      · obtain ⟨hmL, hnMML⟩ := h1aL.1 hmz; obtain ⟨hmR, hnMMR⟩ := h1aR.1 hmz
        have hLS : yL ∈ K.S_1A := Finset.mem_sdiff.mpr ⟨hL1A, fun h => hnMML (Finset.mem_union_right _ h)⟩
        have hRS : yR ∈ K.S_1A := Finset.mem_sdiff.mpr ⟨hR1A, fun h => hnMMR (Finset.mem_union_right _ h)⟩
        by_cases hLRc : K.coordOf yL = K.coordOf yR
        · exact Or.inl ⟨hLS, hRS, hLRc⟩
        · by_cases hLmc : K.coordOf yL = K.coordOf m ∧ K.cInOf yL = !(K.cInOf m)
          · exact Or.inr (Or.inl ⟨hLS, hLmc.1, hLmc.2⟩)
          · by_cases hRmc : K.coordOf yR = K.coordOf m ∧ K.cInOf yR = !(K.cInOf m)
            · exact Or.inr (Or.inr ⟨hRS, hRmc.1, hRmc.2⟩)
            · exfalso
              let T : Finset (Fin 513) := {K.coordOf m, K.coordOf yL, K.coordOf yR}
              have hT1 : ∀ d ∈ T, 1 ≤ d.val := fun d hd => by simp only [T, Finset.mem_insert, Finset.mem_singleton] at hd; rcases hd with rfl | rfl | rfl <;> assumption
              have hT4 : T.card ≤ 4 := le_trans (Finset.card_insert_le _ _) (by have := Finset.card_le_two (a := K.coordOf yL) (b := K.coordOf yR); omega)
              let f : Fin 513 → Bool := fun d => if d = K.coordOf m then K.cInOf m else if d = K.coordOf yL then K.cInOf yL else K.cInOf yR
              have hfL : f (K.coordOf yL) = K.cInOf yL := by
                dsimp only [f]; split_ifs with h1 h2
                · exact (bool_eq_of_ne_not_p8 fun h => hLmc ⟨h1, h⟩).symm
                · rfl
                · exact absurd rfl h2
              have hfR : f (K.coordOf yR) = K.cInOf yR := by
                dsimp only [f]; split_ifs with h1 h2
                · exact (bool_eq_of_ne_not_p8 fun h => hRmc ⟨h1, h⟩).symm
                · exact absurd h2.symm hLRc
                · rfl
              exact finset4_513_cannot_force_output_p8 K.Cmat K.hCmat j T hT1 hT4 f (!majOut) fun x hx hm =>
                (hamn x hx).2.2.1 (by simpa [f] using hm (K.coordOf m) (by simp [T])) (by
                  rw [← hmz]; exact (hzsp _).mpr ⟨(K.i1a_ctrl_in hL1A _ (by rw [← hfL]; exact hm (K.coordOf yL) (by simp [T]))).trans hmL,
                    (K.i1a_ctrl_in hR1A _ (by rw [← hfR]; exact hm (K.coordOf yR) (by simp [T]))).trans hmR⟩)
      · have hmz' : majz = !cz := bool_eq_not_of_ne_p8 hmz
        by_cases hmL : K.majOf yL = cL
        · obtain ⟨hc, hp, hnMM⟩ := h1aL.2.1 hmz' hmL
          exact Or.inr (Or.inl ⟨Finset.mem_sdiff.mpr ⟨hL1A, fun h => hnMM (Finset.mem_union_right _ h)⟩, hc, hp⟩)
        · by_cases hmR : K.majOf yR = cR
          · obtain ⟨hc, hp, hnMM⟩ := h1aR.2.1 hmz' hmR
            exact Or.inr (Or.inr ⟨Finset.mem_sdiff.mpr ⟨hR1A, fun h => hnMM (Finset.mem_union_right _ h)⟩, hc, hp⟩)
          · have hmL' : K.majOf yL = !cL := bool_eq_not_of_ne_p8 hmL
            have hmR' : K.majOf yR = !cR := bool_eq_not_of_ne_p8 hmR
            have hnotMM : ∀ (y w : Fin s) (cy cw : Bool),
                (∀ xb, K.P.trace xb (.gate z) = !majz ↔ (K.P.trace xb (.gate y) = !cy ∧ K.P.trace xb (.gate w) = !cw)) →
                y ∈ K.I_1A → w ∈ K.I_1A → K.majOf y = !cy → K.majOf w = !cw → y ∉ K.L_MM ∪ K.R_MM := by
              intro y w cy cw hsp_yw _ hw1A hmy' hmw' hMM
              obtain ⟨_, uM, jM, majM, huM, rfl, hM⟩ := K.lmm_rmm_ctrl hMM
              have hjne : j ≠ jM := by
                rintro rfl; have hMM2 := (Finset.mem_filter.mp huM).2
                rcases (Finset.mem_filter.mp huMN).2 with ⟨_, hRn⟩ | ⟨hLn, _⟩ <;> [exact hRn hMM2.2; exact hLn hMM2.1]
              exact out_coord_cannot_force_output_p8 K.Cmat K.hCmat j jM hjne (K.coordOf w) (K.i1a_spec hw1A).1 (!majM) (K.cInOf w) majOut
                fun x hx hmM hxw => (hamn x hx).1 (by
                  have h := (hsp_yw _).mpr ⟨((hM x hx).1 hmM).trans hmy', (K.i1a_ctrl_in hw1A _ hxw).trans hmw'⟩
                  rw [hmz', Bool.not_not] at h; exact h)
            have hLS : yL ∈ K.S_1A := Finset.mem_sdiff.mpr ⟨hL1A, fun h => hnotMM yL yR cL cR hzsp hL1A hR1A hmL' hmR' (Finset.mem_union_right _ h)⟩
            have hRS : yR ∈ K.S_1A := Finset.mem_sdiff.mpr ⟨hR1A, fun h => hnotMM yR yL cR cL (fun xb => (hzsp xb).trans and_comm) hR1A hL1A hmR' hmL' (Finset.mem_union_right _ h)⟩
            by_cases hLRc : K.coordOf yL = K.coordOf yR
            · exact Or.inl ⟨hLS, hRS, hLRc⟩
            · exfalso
              exact pair_coord_cannot_force_output_p8 K.Cmat K.hCmat j (K.coordOf yL) (K.coordOf yR) hLa1 hRa1 hLRc (K.cInOf yL) (K.cInOf yR) majOut
                fun x hx hxL hxR => (hamn x hx).1 (by
                  have h := (hzsp _).mpr ⟨(K.i1a_ctrl_in hL1A _ hxL).trans hmL', (K.i1a_ctrl_in hR1A _ hxR).trans hmR'⟩
                  rw [hmz', Bool.not_not] at h; exact h)
    · exact absurd hRU hRnU
  · exact absurd hLU hLnU

private theorem amn_0a_bcoll1_inj_contra {s : ℕ} (K : P8Ctx s) {u₁ u₂ y : Fin s}
    (hu₁ : u₁ ∈ K.A_MN_0A) (hu₂ : u₂ ∈ K.A_MN_0A) (hne : u₁ ≠ u₂)
    (hyS : y ∈ K.S_1A)
    (h1_ch : (K.leftChild (K.zMN u₁) = y ∧ K.rightChild (K.zMN u₁) ∉ K.U ∧
              (K.rightChild (K.zMN u₁) ∈ K.S_1A → K.coordOf (K.rightChild (K.zMN u₁)) ≠ K.coordOf y)) ∨
             (K.rightChild (K.zMN u₁) = y ∧ K.leftChild (K.zMN u₁) ∉ K.U ∧
              (K.leftChild (K.zMN u₁) ∈ K.S_1A → K.coordOf (K.leftChild (K.zMN u₁)) ≠ K.coordOf y)))
    (h2_ch : (K.leftChild (K.zMN u₂) = y ∧ K.rightChild (K.zMN u₂) ∉ K.U ∧
              (K.rightChild (K.zMN u₂) ∈ K.S_1A → K.coordOf (K.rightChild (K.zMN u₂)) ≠ K.coordOf y)) ∨
             (K.rightChild (K.zMN u₂) = y ∧ K.leftChild (K.zMN u₂) ∉ K.U ∧
              (K.leftChild (K.zMN u₂) ∈ K.S_1A → K.coordOf (K.leftChild (K.zMN u₂)) ≠ K.coordOf y)))
    (h1_opp : K.coordOf y = K.coordOf (K.mMN u₁) ∧ K.cInOf y = !(K.cInOf (K.mMN u₁)))
    (h2_opp : K.coordOf y = K.coordOf (K.mMN u₂) ∧ K.cInOf y = !(K.cInOf (K.mMN u₂))) : False := by
  have hy1A := (Finset.mem_sdiff.mp hyS).1; have hya1 : 1 ≤ (K.coordOf y).val := (K.i1a_spec hy1A).1
  have hprep : ∀ {u : Fin s} (hu : u ∈ K.A_MN_0A),
      ((K.leftChild (K.zMN u) = y ∧ K.rightChild (K.zMN u) ∉ K.U ∧
        (K.rightChild (K.zMN u) ∈ K.S_1A → K.coordOf (K.rightChild (K.zMN u)) ≠ K.coordOf y)) ∨
       (K.rightChild (K.zMN u) = y ∧ K.leftChild (K.zMN u) ∉ K.U ∧
        (K.leftChild (K.zMN u) ∈ K.S_1A → K.coordOf (K.leftChild (K.zMN u)) ≠ K.coordOf y))) →
      K.coordOf y = K.coordOf (K.mMN u) ∧ K.cInOf y = !(K.cInOf (K.mMN u)) →
      ∃ (j : Fin 256) (w : Fin s) (cz majOut cy cw majz : Bool),
        u = K.gOut j ∧ (K.leftChild (K.zMN u) = w ∨ K.rightChild (K.zMN u) = w) ∧
        w ∉ K.U ∧ (w ∈ K.S_1A → K.coordOf w ≠ K.coordOf y) ∧
        (∀ x : ZMod Secp256k1.n, x ≠ 0 →
          (K.P.trace (encodeSecpPoint (x • Secp256k1.gen)) (.gate (K.zMN u)) = cz → K.Cmat.eval (encodeSecpPoint (x • Secp256k1.gen)) j = majOut) ∧
          (K.Cmat.eval (encodeSecpPoint (x • Secp256k1.gen)) j = !majOut → K.P.trace (encodeSecpPoint (x • Secp256k1.gen)) (.gate (K.zMN u)) = !cz) ∧
          (encodeSecpPoint (x • Secp256k1.gen) (K.coordOf y) = !(K.cInOf y) →
            K.P.trace (encodeSecpPoint (x • Secp256k1.gen)) (.gate (K.zMN u)) = !cz → K.Cmat.eval (encodeSecpPoint (x • Secp256k1.gen)) j = !majOut) ∧
          (encodeSecpPoint (x • Secp256k1.gen) (K.coordOf y) = !(K.cInOf y) →
            K.Cmat.eval (encodeSecpPoint (x • Secp256k1.gen)) j = majOut → K.P.trace (encodeSecpPoint (x • Secp256k1.gen)) (.gate (K.zMN u)) = cz)) ∧
        (∀ xb : Fin 513 → Bool, K.P.trace xb (.gate (K.zMN u)) = !majz ↔ (K.P.trace xb (.gate y) = !cy ∧ K.P.trace xb (.gate w) = !cw)) ∧
        ((majz = cz ∧ K.majOf y = !cy) ∨ (majz = !cz ∧ K.majOf y = cy)) := by
    intro u hu hch hopp
    rcases Finset.mem_filter.mp hu with ⟨huMN, hz0A⟩
    obtain ⟨_, _, j, cz, majOut, rfl, hamn⟩ := K.amn_spec huMN
    obtain ⟨_, _, _, _, _, cL, cR, majz, hzsp⟩ := K.i0a_spec hz0A
    have hcm : K.cInOf (K.mMN (K.gOut j)) = !(K.cInOf y) := by rw [hopp.2, Bool.not_not]
    have hamn' : ∀ x : ZMod Secp256k1.n, x ≠ 0 →
        (K.P.trace (encodeSecpPoint (x • Secp256k1.gen)) (.gate (K.zMN (K.gOut j))) = cz → K.Cmat.eval (encodeSecpPoint (x • Secp256k1.gen)) j = majOut) ∧
        (K.Cmat.eval (encodeSecpPoint (x • Secp256k1.gen)) j = !majOut → K.P.trace (encodeSecpPoint (x • Secp256k1.gen)) (.gate (K.zMN (K.gOut j))) = !cz) ∧
        (encodeSecpPoint (x • Secp256k1.gen) (K.coordOf y) = !(K.cInOf y) →
          K.P.trace (encodeSecpPoint (x • Secp256k1.gen)) (.gate (K.zMN (K.gOut j))) = !cz → K.Cmat.eval (encodeSecpPoint (x • Secp256k1.gen)) j = !majOut) ∧
        (encodeSecpPoint (x • Secp256k1.gen) (K.coordOf y) = !(K.cInOf y) →
          K.Cmat.eval (encodeSecpPoint (x • Secp256k1.gen)) j = majOut → K.P.trace (encodeSecpPoint (x • Secp256k1.gen)) (.gate (K.zMN (K.gOut j))) = cz) :=
      fun x hx => by have h := hamn x hx; rw [← hopp.1, hcm] at h; exact h
    have hex : ∃ (w : Fin s) (cy cw : Bool), (K.leftChild (K.zMN (K.gOut j)) = w ∨ K.rightChild (K.zMN (K.gOut j)) = w) ∧
        w ∉ K.U ∧ (w ∈ K.S_1A → K.coordOf w ≠ K.coordOf y) ∧
        (∀ xb : Fin 513 → Bool, K.P.trace xb (.gate (K.zMN (K.gOut j))) = !majz ↔ (K.P.trace xb (.gate y) = !cy ∧ K.P.trace xb (.gate w) = !cw)) := by
      rcases hch with ⟨hL, hRnU, hRnc⟩ | ⟨hR, hLnU, hLnc⟩
      · exact ⟨K.rightChild (K.zMN (K.gOut j)), cL, cR, Or.inr rfl, hRnU, hRnc, fun xb => by rw [← hL]; exact hzsp xb⟩
      · exact ⟨K.leftChild (K.zMN (K.gOut j)), cR, cL, Or.inl rfl, hLnU, hLnc, fun xb => by rw [← hR]; exact (hzsp xb).trans and_comm⟩
    obtain ⟨w, cy, cw, hw_ch, hwnU, hwnc, hsp_yw⟩ := hex
    have htype : (majz = cz ∧ K.majOf y = !cy) ∨ (majz = !cz ∧ K.majOf y = cy) := by
      have hamn2 : ∀ x : ZMod Secp256k1.n, x ≠ 0 →
          (K.P.trace (encodeSecpPoint (x • Secp256k1.gen)) (.gate (K.zMN (K.gOut j))) = cz → K.Cmat.eval (encodeSecpPoint (x • Secp256k1.gen)) j = majOut) ∧
          (encodeSecpPoint (x • Secp256k1.gen) (K.coordOf (K.mMN (K.gOut j))) = K.cInOf (K.mMN (K.gOut j)) →
            K.P.trace (encodeSecpPoint (x • Secp256k1.gen)) (.gate (K.zMN (K.gOut j))) = !cz → K.Cmat.eval (encodeSecpPoint (x • Secp256k1.gen)) j = !majOut) :=
        fun x hx => ⟨(hamn x hx).1, (hamn x hx).2.2.1⟩
      by_cases hmz : majz = cz
      · exact Or.inl ⟨hmz, (K.amn_0a_i1a_child hu rfl hamn2 (i0_ctrl_p8 hsp_yw).1 hy1A).1 hmz |>.1⟩
      · have hmz' : majz = !cz := bool_eq_not_of_ne_p8 hmz
        by_cases hmy : K.majOf y = cy
        · exact Or.inr ⟨hmz', hmy⟩
        · exfalso; have hmy' : K.majOf y = !cy := bool_eq_not_of_ne_p8 hmy
          rcases K.amn_0a_child_mem hu hw_ch with hw2A | hwZP | hw1A | hwU
          · obtain ⟨_, _, d, cd, hd1, hda, hw_xd⟩ := K.amn_0a_i2a_child hu rfl hamn2 (i0_ctrl_p8 hsp_yw).2 hw2A
            have hyd : K.coordOf y ≠ d := fun h => hda (hopp.1.symm.trans h).symm
            exact pair_coord_cannot_force_output_p8 K.Cmat K.hCmat j (K.coordOf y) d hya1 hd1 hyd (K.cInOf y) cd majOut fun x hx hxy hxd =>
              (hamn x hx).1 (by have h := (hsp_yw _).mpr ⟨(K.i1a_ctrl_in hy1A _ hxy).trans hmy', hw_xd _ hxd⟩; rw [hmz', Bool.not_not] at h; exact h)
          · obtain ⟨u', j', cw', maj', _, rfl, hread', hsp'⟩ := K.pzr_ctrl hwZP
            obtain ⟨hne', hcw_eq⟩ := K.amn_0a_pzr_child hu hw_ch rfl hamn2 (i0_ctrl_p8 hsp_yw).2 hwZP rfl hread' (fun x hx => (hsp' x hx).2)
            have hjne : j ≠ j' := fun h => hne' (congrArg K.gOut h.symm)
            exact out_coord_cannot_force_output_p8 K.Cmat K.hCmat j j' hjne (K.coordOf y) hya1 (!maj') (K.cInOf y) majOut fun x hx hm' hxy =>
              (hamn x hx).1 (by have h := (hsp_yw _).mpr ⟨(K.i1a_ctrl_in hy1A _ hxy).trans hmy', hcw_eq ▸ (hsp' x hx).2 hm'⟩; rw [hmz', Bool.not_not] at h; exact h)
          · have h1aw := K.amn_0a_i1a_child hu rfl hamn2 (i0_ctrl_p8 hsp_yw).2 hw1A
            by_cases hmw : K.majOf w = cw
            · obtain ⟨hcw, _, hnMMw⟩ := h1aw.2.1 hmz' hmw
              exact hwnc (Finset.mem_sdiff.mpr ⟨hw1A, fun h => hnMMw (Finset.mem_union_right _ h)⟩) (hcw.trans hopp.1.symm)
            · have hmw' : K.majOf w = !cw := bool_eq_not_of_ne_p8 hmw
              by_cases hwMM : w ∈ K.L_MM ∪ K.R_MM
              · obtain ⟨_, uM, jM, majM, huM, rfl, hM⟩ := K.lmm_rmm_ctrl hwMM
                have hjne : j ≠ jM := by
                  rintro rfl; have hMM2 := (Finset.mem_filter.mp huM).2
                  rcases (Finset.mem_filter.mp huMN).2 with ⟨_, hRn⟩ | ⟨hLn, _⟩ <;> [exact hRn hMM2.2; exact hLn hMM2.1]
                exact out_coord_cannot_force_output_p8 K.Cmat K.hCmat j jM hjne (K.coordOf y) hya1 (!majM) (K.cInOf y) majOut fun x hx hmM hxy =>
                  (hamn x hx).1 (by have h := (hsp_yw _).mpr ⟨(K.i1a_ctrl_in hy1A _ hxy).trans hmy', ((hM x hx).1 hmM).trans hmw'⟩; rw [hmz', Bool.not_not] at h; exact h)
              · have hwS : w ∈ K.S_1A := Finset.mem_sdiff.mpr ⟨hw1A, fun h => hwMM (Finset.mem_union_right _ h)⟩
                exact pair_coord_cannot_force_output_p8 K.Cmat K.hCmat j (K.coordOf y) (K.coordOf w) hya1 (K.i1a_spec hw1A).1 (Ne.symm (hwnc hwS))
                  (K.cInOf y) (K.cInOf w) majOut fun x hx hxy hxw =>
                  (hamn x hx).1 (by have h := (hsp_yw _).mpr ⟨(K.i1a_ctrl_in hy1A _ hxy).trans hmy', (K.i1a_ctrl_in hw1A _ hxw).trans hmw'⟩; rw [hmz', Bool.not_not] at h; exact h)
          · exact hwnU hwU
    exact ⟨j, w, cz, majOut, cy, cw, majz, rfl, hw_ch, hwnU, hwnc, hamn', hsp_yw, htype⟩
  obtain ⟨j₁, w₁, cz₁, maj₁, cy₁, cw₁, majz₁, rfl, hw₁_ch, hw₁nU, hw₁nc, hamn₁, hsp₁, hty₁⟩ := hprep hu₁ h1_ch h1_opp
  obtain ⟨j₂, w₂, cz₂, maj₂, cy₂, cw₂, majz₂, rfl, hw₂_ch, hw₂nU, hw₂nc, hamn₂, hsp₂, hty₂⟩ := hprep hu₂ h2_ch h2_opp
  have hjne : j₁ ≠ j₂ := fun h => hne (congrArg K.gOut h)
  have h1_hamn2 : ∀ x : ZMod Secp256k1.n, x ≠ 0 →
      (K.P.trace (encodeSecpPoint (x • Secp256k1.gen)) (.gate (K.zMN (K.gOut j₁))) = cz₁ → K.Cmat.eval (encodeSecpPoint (x • Secp256k1.gen)) j₁ = maj₁) ∧
      (encodeSecpPoint (x • Secp256k1.gen) (K.coordOf (K.mMN (K.gOut j₁))) = K.cInOf (K.mMN (K.gOut j₁)) →
        K.P.trace (encodeSecpPoint (x • Secp256k1.gen)) (.gate (K.zMN (K.gOut j₁))) = !cz₁ → K.Cmat.eval (encodeSecpPoint (x • Secp256k1.gen)) j₁ = !maj₁) :=
    fun x hx => ⟨(hamn₁ x hx).1, fun hxa hz => (hamn₁ x hx).2.2.1 (by rw [h1_opp.1]; rw [h1_opp.2, Bool.not_not]; exact hxa) hz⟩
  have h2_hamn2 : ∀ x : ZMod Secp256k1.n, x ≠ 0 →
      (K.P.trace (encodeSecpPoint (x • Secp256k1.gen)) (.gate (K.zMN (K.gOut j₂))) = cz₂ → K.Cmat.eval (encodeSecpPoint (x • Secp256k1.gen)) j₂ = maj₂) ∧
      (encodeSecpPoint (x • Secp256k1.gen) (K.coordOf (K.mMN (K.gOut j₂))) = K.cInOf (K.mMN (K.gOut j₂)) →
        K.P.trace (encodeSecpPoint (x • Secp256k1.gen)) (.gate (K.zMN (K.gOut j₂))) = !cz₂ → K.Cmat.eval (encodeSecpPoint (x • Secp256k1.gen)) j₂ = !maj₂) :=
    fun x hx => ⟨(hamn₂ x hx).1, fun hxa hz => (hamn₂ x hx).2.2.1 (by rw [h2_opp.1]; rw [h2_opp.2, Bool.not_not]; exact hxa) hz⟩
  rcases hty₁ with ⟨hmz₁, hmy₁⟩ | ⟨hmz₁, hmy₁⟩ <;> rcases hty₂ with ⟨hmz₂, hmy₂⟩ | ⟨hmz₂, hmy₂⟩
  · -- Both Type P on y:
    have h1_forces_y : ∀ x : ZMod Secp256k1.n, x ≠ 0 → K.Cmat.eval (encodeSecpPoint (x • Secp256k1.gen)) j₁ = !maj₁ →
        K.P.trace (encodeSecpPoint (x • Secp256k1.gen)) (.gate y) = !cy₂ := fun x hx hm1 => by
      have h := ((hsp₁ _).mp (hmz₁.symm ▸ (hamn₁ x hx).2.1 hm1)).1
      rw [← hmy₁, hmy₂] at h; exact h
    rcases K.amn_0a_child_mem hu₂ hw₂_ch with hw2A | hwZP | hw1A | hwU
    · exact absurd (K.amn_0a_i2a_child hu₂ rfl h2_hamn2 (i0_ctrl_p8 hsp₂).2 hw2A).1 (by rw [hmz₂]; cases cz₂ <;> decide)
    · obtain ⟨u', j', cw', maj', _, rfl, hread', hsp'⟩ := K.pzr_ctrl hwZP
      obtain ⟨hne', hcw_eq⟩ := K.amn_0a_pzr_child hu₂ hw₂_ch rfl h2_hamn2 (i0_ctrl_p8 hsp₂).2 hwZP rfl hread' (fun x hx => (hsp' x hx).2)
      have hj2' : j₂ ≠ j' := fun h => hne' (congrArg K.gOut h.symm)
      by_cases hj1' : j₁ = j'
      · subst hj1'
        have hcz1_eq : cw₂ = cz₁ := by
          have hw2_eq : w₂ = K.zMN (K.gOut j₁) := by
            have hw2_ni : w₂ ∉ K.I_1A := by
              have hN : w₂ ∈ K.I_non1A := by
                rcases Finset.mem_union.mp hwZP with hZ | hP
                · exact (Finset.mem_sdiff.mp (K.c5_pnn.2.1 hZ)).1
                · exact (Finset.mem_sdiff.mp (K.c5_pnn.2.2.1 hP)).1
              intro h1A; rcases Finset.mem_union.mp hN with h1L | h0
              · have ha := (Finset.mem_filter.mp h1A).2.2; unfold isAndTypeB2Op at ha; simp [(Finset.mem_filter.mp h1L).2.2] at ha
              · have h1 := (Finset.mem_filter.mp h1A).2.1; have h0' := (Finset.mem_filter.mp h0).2; omega
            rcases (Finset.mem_filter.mp (Finset.mem_filter.mp hu₁).1).2 with ⟨hL, _⟩ | ⟨hL, hR⟩
            · rcases hread' with h | h
              · exact absurd (h ▸ hL) hw2_ni
              · dsimp only [zMN]; split_ifs; exact h.symm
            · rcases hread' with h | h
              · dsimp only [zMN]; split_ifs; exact h.symm
              · exact absurd (h ▸ hR) hw2_ni
          subst hw2_eq
          by_contra hne_c; have hnot : (!cw₂) = cz₁ := (bool_eq_not_of_ne_p8 (Ne.symm hne_c)).symm
          obtain ⟨k, hlo, hhi, hk1, hk2⟩ := all4_output_pair_p8 j₁ j₂ hjne (!maj₁) (!maj₂)
          have hne0 := zmod_ne_zero_of_unique_range_p8 hlo hhi
          have hwv := ((hsp₂ _).mp (hmz₂.symm ▸ (hamn₂ _ hne0).2.1 (by rw [exact_b2_eval_at_unique_p8 K.Cmat K.hCmat hlo hhi j₂, hk2]))).2
          have hf := (hamn₁ _ hne0).1 (hwv.trans hnot)
          rw [exact_b2_eval_at_unique_p8 K.Cmat K.hCmat hlo hhi j₁, hk1] at hf; cases maj₁ <;> cases hf
        have hw2_eq : w₂ = K.zMN (K.gOut j₁) := by
          have hw2_ni : w₂ ∉ K.I_1A := by
            have hN : w₂ ∈ K.I_non1A := by
              rcases Finset.mem_union.mp hwZP with hZ | hP
              · exact (Finset.mem_sdiff.mp (K.c5_pnn.2.1 hZ)).1
              · exact (Finset.mem_sdiff.mp (K.c5_pnn.2.2.1 hP)).1
            intro h1A; rcases Finset.mem_union.mp hN with h1L | h0
            · have ha := (Finset.mem_filter.mp h1A).2.2; unfold isAndTypeB2Op at ha; simp [(Finset.mem_filter.mp h1L).2.2] at ha
            · have h1 := (Finset.mem_filter.mp h1A).2.1; have h0' := (Finset.mem_filter.mp h0).2; omega
          rcases (Finset.mem_filter.mp (Finset.mem_filter.mp hu₁).1).2 with ⟨hL, _⟩ | ⟨hL, hR⟩
          · rcases hread' with h | h
            · exact absurd (h ▸ hL) hw2_ni
            · dsimp only [zMN]; split_ifs; exact h.symm
          · rcases hread' with h | h
            · dsimp only [zMN]; split_ifs; exact h.symm
            · exact absurd (h ▸ hR) hw2_ni
        exact out_coord_cannot_force_output_p8 K.Cmat K.hCmat j₁ j₂ hjne (K.coordOf y) hya1 (!maj₂) (!(K.cInOf y)) (!maj₁) fun x hx hm2 hxy =>
          (hamn₁ x hx).2.2.1 hxy (by rw [← hw2_eq, ← hcz1_eq]; exact ((hsp₂ _).mp (hmz₂.symm ▸ (hamn₂ x hx).2.1 hm2)).2)
      · exact two_out_coord_cannot_force_output_p8 K.Cmat K.hCmat j₂ j₁ j' (Ne.symm hjne) hj2' hj1' (K.coordOf y) hya1 (!maj₁) (!maj') (!(K.cInOf y)) (!maj₂)
          fun x hx hm1 hm' hxy => (hamn₂ x hx).2.2.1 hxy (by rw [← hmz₂]; exact (hsp₂ _).mpr ⟨h1_forces_y x hx hm1, hcw_eq ▸ (hsp' x hx).2 hm'⟩)
    · obtain ⟨hmw', hnMMw⟩ := (K.amn_0a_i1a_child hu₂ rfl h2_hamn2 (i0_ctrl_p8 hsp₂).2 hw1A).1 hmz₂
      have hwS : w₂ ∈ K.S_1A := Finset.mem_sdiff.mpr ⟨hw1A, fun h => hnMMw (Finset.mem_union_right _ h)⟩
      exact out_pair_coord_cannot_force_output_p8 K.Cmat K.hCmat j₂ j₁ (Ne.symm hjne) (K.coordOf y) (K.coordOf w₂) hya1 (K.i1a_spec hw1A).1 (Ne.symm (hw₂nc hwS))
        (!maj₁) (!(K.cInOf y)) (K.cInOf w₂) (!maj₂) fun x hx hm1 hxy hxw =>
        (hamn₂ x hx).2.2.1 hxy (by rw [← hmz₂]; exact (hsp₂ _).mpr ⟨h1_forces_y x hx hm1, (K.i1a_ctrl_in hw1A _ hxw).trans hmw'⟩)
    · exact hw₂nU hwU
  · -- u₁ Type P, u₂ Type N-a: u₂ forces y = !maj_y = cy₁ → k_{j1} = maj₁!
    have hny_eq : (!cy₂) = cy₁ := by rw [← hmy₂, hmy₁, Bool.not_not]
    exact out_coord_cannot_force_output_p8 K.Cmat K.hCmat j₁ j₂ hjne (K.coordOf y) hya1 maj₂ (!(K.cInOf y)) maj₁ fun x hx hm2 hxy =>
      (hamn₁ x hx).1 (by
        have hy_v : K.P.trace (encodeSecpPoint (x • Secp256k1.gen)) (.gate y) = !cy₂ :=
          ((hsp₂ _).mp (by rw [hmz₂, Bool.not_not]; exact (hamn₂ x hx).2.2.2 hxy hm2)).1
        exact ((i0_ctrl_p8 hsp₁).1 _ (hy_v.trans hny_eq)).trans hmz₁)
  · -- u₁ Type N-a, u₂ Type P: symmetric!
    have hny_eq : (!cy₁) = cy₂ := by rw [← hmy₁, hmy₂, Bool.not_not]
    exact out_coord_cannot_force_output_p8 K.Cmat K.hCmat j₂ j₁ (Ne.symm hjne) (K.coordOf y) hya1 maj₁ (!(K.cInOf y)) maj₂ fun x hx hm1 hxy =>
      (hamn₂ x hx).1 (by
        have hy_v : K.P.trace (encodeSecpPoint (x • Secp256k1.gen)) (.gate y) = !cy₁ :=
          ((hsp₁ _).mp (by rw [hmz₁, Bool.not_not]; exact (hamn₁ x hx).2.2.2 hxy hm1)).1
        exact ((i0_ctrl_p8 hsp₂).1 _ (hy_v.trans hny_eq)).trans hmz₂)
  · -- Both Type N-a on y:
    have h1_forces_y : ∀ x : ZMod Secp256k1.n, x ≠ 0 →
        K.Cmat.eval (encodeSecpPoint (x • Secp256k1.gen)) j₁ = maj₁ →
        encodeSecpPoint (x • Secp256k1.gen) (K.coordOf y) = !(K.cInOf y) →
        K.P.trace (encodeSecpPoint (x • Secp256k1.gen)) (.gate y) = !cy₂ := fun x hx hm1 hxy => by
      have h := ((hsp₁ _).mp (by rw [hmz₁, Bool.not_not]; exact (hamn₁ x hx).2.2.2 hxy hm1)).1
      rw [← hmy₁, hmy₂] at h; exact h
    rcases K.amn_0a_child_mem hu₂ hw₂_ch with hw2A | hwZP | hw1A | hwU
    · obtain ⟨_, hw_xa, _⟩ := K.amn_0a_i2a_child hu₂ rfl h2_hamn2 (i0_ctrl_p8 hsp₂).2 hw2A
      have hw_xy : ∀ xb : Fin 513 → Bool, xb (K.coordOf y) = !(K.cInOf y) → K.P.trace xb (.gate w₂) = !cw₂ := fun xb hxy =>
        hw_xa xb (by rw [← h2_opp.1, hxy, h2_opp.2, Bool.not_not])
      exact out_coord_cannot_force_output_p8 K.Cmat K.hCmat j₂ j₁ (Ne.symm hjne) (K.coordOf y) hya1 maj₁ (!(K.cInOf y)) maj₂ fun x hx hm1 hxy =>
        (hamn₂ x hx).1 (by have h := (hsp₂ _).mpr ⟨h1_forces_y x hx hm1 hxy, hw_xy _ hxy⟩; rw [hmz₂, Bool.not_not] at h; exact h)
    · obtain ⟨u', j', cw', maj', _, rfl, hread', hsp'⟩ := K.pzr_ctrl hwZP
      obtain ⟨hne', hcw_eq⟩ := K.amn_0a_pzr_child hu₂ hw₂_ch rfl h2_hamn2 (i0_ctrl_p8 hsp₂).2 hwZP rfl hread' (fun x hx => (hsp' x hx).2)
      have hj2' : j₂ ≠ j' := fun h => hne' (congrArg K.gOut h.symm)
      by_cases hj1' : j₁ = j'
      · subst hj1'
        have hw2_eq : w₂ = K.zMN (K.gOut j₁) := by
          have hw2_ni : w₂ ∉ K.I_1A := by
            have hN : w₂ ∈ K.I_non1A := by
              rcases Finset.mem_union.mp hwZP with hZ | hP
              · exact (Finset.mem_sdiff.mp (K.c5_pnn.2.1 hZ)).1
              · exact (Finset.mem_sdiff.mp (K.c5_pnn.2.2.1 hP)).1
            intro h1A; rcases Finset.mem_union.mp hN with h1L | h0
            · have ha := (Finset.mem_filter.mp h1A).2.2; unfold isAndTypeB2Op at ha; simp [(Finset.mem_filter.mp h1L).2.2] at ha
            · have h1 := (Finset.mem_filter.mp h1A).2.1; have h0' := (Finset.mem_filter.mp h0).2; omega
          rcases (Finset.mem_filter.mp (Finset.mem_filter.mp hu₁).1).2 with ⟨hL, _⟩ | ⟨hL, hR⟩
          · rcases hread' with h | h
            · exact absurd (h ▸ hL) hw2_ni
            · dsimp only [zMN]; split_ifs; exact h.symm
          · rcases hread' with h | h
            · dsimp only [zMN]; split_ifs; exact h.symm
            · exact absurd (h ▸ hR) hw2_ni
        have hcz1_eq : cw₂ = cz₁ := by
          by_contra hne_c; have hnot : (!cz₁) = cw₂ := (bool_eq_not_of_ne_p8 hne_c).symm
          exact out_coord_cannot_force_output_p8 K.Cmat K.hCmat j₂ j₁ (Ne.symm hjne) (K.coordOf y) hya1 (!maj₁) (!(K.cInOf y)) (!maj₂) fun x hx hm1 hxy =>
            (hamn₂ x hx).2.2.1 hxy (((i0_ctrl_p8 hsp₂).2 _ (by rw [hw2_eq]; exact ((hamn₁ x hx).2.1 hm1).trans hnot)).trans hmz₂)
        exact out_coord_cannot_force_output_p8 K.Cmat K.hCmat j₂ j₁ (Ne.symm hjne) (K.coordOf y) hya1 maj₁ (!(K.cInOf y)) (!maj₂) fun x hx hm1 hxy =>
          (hamn₂ x hx).2.2.1 hxy (((i0_ctrl_p8 hsp₂).2 _ (by rw [hw2_eq, hcz1_eq]; exact (hamn₁ x hx).2.2.2 hxy hm1)).trans hmz₂)
      · exact two_out_coord_cannot_force_output_p8 K.Cmat K.hCmat j₂ j₁ j' (Ne.symm hjne) hj2' hj1' (K.coordOf y) hya1 maj₁ (!maj') (!(K.cInOf y)) maj₂
          fun x hx hm1 hm' hxy => (hamn₂ x hx).1 (by have h := (hsp₂ _).mpr ⟨h1_forces_y x hx hm1 hxy, hcw_eq ▸ (hsp' x hx).2 hm'⟩; rw [hmz₂, Bool.not_not] at h; exact h)
    · have h1aw := K.amn_0a_i1a_child hu₂ rfl h2_hamn2 (i0_ctrl_p8 hsp₂).2 hw1A
      by_cases hmw : K.majOf w₂ = cw₂
      · obtain ⟨hcw, _, hnMMw⟩ := h1aw.2.1 hmz₂ hmw
        exact hw₂nc (Finset.mem_sdiff.mpr ⟨hw1A, fun h => hnMMw (Finset.mem_union_right _ h)⟩) (hcw.trans h2_opp.1.symm)
      · have hmw' : K.majOf w₂ = !cw₂ := bool_eq_not_of_ne_p8 hmw
        by_cases hwMM : w₂ ∈ K.L_MM ∪ K.R_MM
        · obtain ⟨hcw, hpw⟩ := h1aw.2.2 hmz₂ hmw' hwMM
          have hpw' : K.cInOf w₂ = !(K.cInOf y) := by rw [hpw, h2_opp.2, Bool.not_not]
          exact out_coord_cannot_force_output_p8 K.Cmat K.hCmat j₂ j₁ (Ne.symm hjne) (K.coordOf y) hya1 maj₁ (!(K.cInOf y)) maj₂ fun x hx hm1 hxy =>
            (hamn₂ x hx).1 (by
              have h := (hsp₂ _).mpr ⟨h1_forces_y x hx hm1 hxy, (K.i1a_ctrl_in hw1A _ (by rw [hcw, ← h2_opp.1, hpw']; exact hxy)).trans hmw'⟩
              rw [hmz₂, Bool.not_not] at h; exact h)
        · have hwS : w₂ ∈ K.S_1A := Finset.mem_sdiff.mpr ⟨hw1A, fun h => hwMM (Finset.mem_union_right _ h)⟩
          exact out_pair_coord_cannot_force_output_p8 K.Cmat K.hCmat j₂ j₁ (Ne.symm hjne) (K.coordOf y) (K.coordOf w₂) hya1 (K.i1a_spec hw1A).1 (Ne.symm (hw₂nc hwS))
            maj₁ (!(K.cInOf y)) (K.cInOf w₂) maj₂ fun x hx hm1 hxy hxw =>
            (hamn₂ x hx).1 (by have h := (hsp₂ _).mpr ⟨h1_forces_y x hx hm1 hxy, (K.i1a_ctrl_in hw1A _ hxw).trans hmw'⟩; rw [hmz₂, Bool.not_not] at h; exact h)
    · exact hw₂nU hwU

private def ceUOf {s : ℕ} (K : P8Ctx s) (z : Fin s) : Bool :=
  let t := andTypeTripleP8 (K.P.lines z).op
  if K.leftChild z ∈ K.U then t.1 else t.2.1

private def eUOf {s : ℕ} (K : P8Ctx s) (z : Fin s) : Fin s :=
  if K.leftChild z ∈ K.U then K.leftChild z else K.rightChild z

private def yUOf {s : ℕ} (K : P8Ctx s) (z : Fin s) : Fin s :=
  if K.leftChild z ∈ K.U then K.rightChild z else K.leftChild z

private theorem amn_0a_be0_pair_rule {s : ℕ} (K : P8Ctx s) {u₁ u₂ : Fin s}
    (hu₁ : u₁ ∈ K.A_MN_0A) (hu₂ : u₂ ∈ K.A_MN_0A) (hne : u₁ ≠ u₂)
    (he₁ : K.eUOf (K.zMN u₁) ∈ K.U) (hy₁nU : K.yUOf (K.zMN u₁) ∉ K.U)
    (he₂ : K.eUOf (K.zMN u₂) ∈ K.U) (hy₂nU : K.yUOf (K.zMN u₂) ∉ K.U)
    (he_eq : K.eUOf (K.zMN u₁) = K.eUOf (K.zMN u₂))
    (hce_eq : K.ceUOf (K.zMN u₁) = K.ceUOf (K.zMN u₂))
    (h1_not_opp : ¬ (K.yUOf (K.zMN u₁) ∈ K.S_1A ∧ K.coordOf (K.yUOf (K.zMN u₁)) = K.coordOf (K.mMN u₁) ∧
                     K.cInOf (K.yUOf (K.zMN u₁)) = !(K.cInOf (K.mMN u₁))))
    (h2_not_opp : ¬ (K.yUOf (K.zMN u₂) ∈ K.S_1A ∧ K.coordOf (K.yUOf (K.zMN u₂)) = K.coordOf (K.mMN u₂) ∧
                     K.cInOf (K.yUOf (K.zMN u₂)) = !(K.cInOf (K.mMN u₂)))) :
    K.yUOf (K.zMN u₂) = K.zMN u₁ ∨ K.yUOf (K.zMN u₁) = K.zMN u₂ ∨
    (K.yUOf (K.zMN u₂) ∈ K.I_1A ∧
      K.coordOf (K.yUOf (K.zMN u₂)) = K.coordOf (K.mMN u₁) ∧
      K.cInOf (K.yUOf (K.zMN u₂)) = !(K.cInOf (K.mMN u₁)) ∧
      K.yUOf (K.zMN u₁) ∈ K.I_1A ∧
      K.coordOf (K.yUOf (K.zMN u₁)) = K.coordOf (K.mMN u₂) ∧
      K.cInOf (K.yUOf (K.zMN u₁)) = !(K.cInOf (K.mMN u₂)) ∧
      (K.yUOf (K.zMN u₁) ∈ K.L_MM ∪ K.R_MM → K.cInOf (K.yUOf (K.zMN u₁)) = K.cInOf (K.mMN u₁))) := by
  have hprep : ∀ {u : Fin s} (hu : u ∈ K.A_MN_0A), K.eUOf (K.zMN u) ∈ K.U → K.yUOf (K.zMN u) ∉ K.U →
      ∃ (j : Fin 256) (cz majOut cy majz : Bool), u = K.gOut j ∧
        (K.leftChild (K.zMN u) = K.yUOf (K.zMN u) ∨ K.rightChild (K.zMN u) = K.yUOf (K.zMN u)) ∧
        (∀ x : ZMod Secp256k1.n, x ≠ 0 →
          (K.P.trace (encodeSecpPoint (x • Secp256k1.gen)) (.gate (K.zMN u)) = cz → K.Cmat.eval (encodeSecpPoint (x • Secp256k1.gen)) j = majOut) ∧
          (K.Cmat.eval (encodeSecpPoint (x • Secp256k1.gen)) j = !majOut → K.P.trace (encodeSecpPoint (x • Secp256k1.gen)) (.gate (K.zMN u)) = !cz) ∧
          (encodeSecpPoint (x • Secp256k1.gen) (K.coordOf (K.mMN u)) = K.cInOf (K.mMN u) →
            K.P.trace (encodeSecpPoint (x • Secp256k1.gen)) (.gate (K.zMN u)) = !cz → K.Cmat.eval (encodeSecpPoint (x • Secp256k1.gen)) j = !majOut) ∧
          (encodeSecpPoint (x • Secp256k1.gen) (K.coordOf (K.mMN u)) = K.cInOf (K.mMN u) →
            K.Cmat.eval (encodeSecpPoint (x • Secp256k1.gen)) j = majOut → K.P.trace (encodeSecpPoint (x • Secp256k1.gen)) (.gate (K.zMN u)) = cz)) ∧
        (∀ xb : Fin 513 → Bool, K.P.trace xb (.gate (K.zMN u)) = !majz ↔
          (K.P.trace xb (.gate (K.eUOf (K.zMN u))) = !(K.ceUOf (K.zMN u)) ∧ K.P.trace xb (.gate (K.yUOf (K.zMN u))) = !cy)) := by
    intro u hu _ _
    rcases Finset.mem_filter.mp hu with ⟨huMN, hz0A⟩
    obtain ⟨_, _, j, cz, majOut, rfl, hamn⟩ := K.amn_spec huMN
    obtain ⟨_, _, _, _, _, hzsp⟩ := K.i0a_spec_canon hz0A
    set t := andTypeTripleP8 (K.P.lines (K.zMN (K.gOut j))).op
    by_cases hLU : K.leftChild (K.zMN (K.gOut j)) ∈ K.U
    · refine ⟨j, cz, majOut, t.2.1, t.2.2, rfl, Or.inr (by simp [yUOf, hLU]), hamn, fun xb => ?_⟩
      simp only [eUOf, yUOf, ceUOf, hLU, ↓reduceIte]; exact hzsp xb
    · refine ⟨j, cz, majOut, t.1, t.2.2, rfl, Or.inl (by simp [yUOf, hLU]), hamn, fun xb => ?_⟩
      simp only [eUOf, yUOf, ceUOf, hLU, ↓reduceIte]; exact (hzsp xb).trans and_comm
  obtain ⟨j₁, cz₁, maj₁, cy₁, majz₁, rfl, hy₁_ch, hamn₁, hsp₁⟩ := hprep hu₁ he₁ hy₁nU
  obtain ⟨j₂, cz₂, maj₂, cy₂, majz₂, rfl, hy₂_ch, hamn₂, hsp₂⟩ := hprep hu₂ he₂ hy₂nU
  have hjne : j₁ ≠ j₂ := fun h => hne (congrArg K.gOut h)
  have hm₁S := (K.amn_spec (Finset.mem_filter.mp hu₁).1).1
  have hm₂S := (K.amn_spec (Finset.mem_filter.mp hu₂).1).1
  have ha₁ : 1 ≤ (K.coordOf (K.mMN (K.gOut j₁))).val := (K.i1a_spec (Finset.mem_sdiff.mp hm₁S).1).1
  have ha₂ : 1 ≤ (K.coordOf (K.mMN (K.gOut j₂))).val := (K.i1a_spec (Finset.mem_sdiff.mp hm₂S).1).1
  set e := K.eUOf (K.zMN (K.gOut j₁)); set ce := K.ceUOf (K.zMN (K.gOut j₁))
  set y₁ := K.yUOf (K.zMN (K.gOut j₁)); set y₂ := K.yUOf (K.zMN (K.gOut j₂))
  have hsp₂' : ∀ xb : Fin 513 → Bool, K.P.trace xb (.gate (K.zMN (K.gOut j₂))) = !majz₂ ↔
      (K.P.trace xb (.gate e) = !ce ∧ K.P.trace xb (.gate y₂) = !cy₂) := fun xb => by
    rw [he_eq, hce_eq]; exact hsp₂ xb
  have h1_hamn2 : ∀ x : ZMod Secp256k1.n, x ≠ 0 →
      (K.P.trace (encodeSecpPoint (x • Secp256k1.gen)) (.gate (K.zMN (K.gOut j₁))) = cz₁ → K.Cmat.eval (encodeSecpPoint (x • Secp256k1.gen)) j₁ = maj₁) ∧
      (encodeSecpPoint (x • Secp256k1.gen) (K.coordOf (K.mMN (K.gOut j₁))) = K.cInOf (K.mMN (K.gOut j₁)) →
        K.P.trace (encodeSecpPoint (x • Secp256k1.gen)) (.gate (K.zMN (K.gOut j₁))) = !cz₁ → K.Cmat.eval (encodeSecpPoint (x • Secp256k1.gen)) j₁ = !maj₁) :=
    fun x hx => ⟨(hamn₁ x hx).1, (hamn₁ x hx).2.2.1⟩
  have h2_hamn2 : ∀ x : ZMod Secp256k1.n, x ≠ 0 →
      (K.P.trace (encodeSecpPoint (x • Secp256k1.gen)) (.gate (K.zMN (K.gOut j₂))) = cz₂ → K.Cmat.eval (encodeSecpPoint (x • Secp256k1.gen)) j₂ = maj₂) ∧
      (encodeSecpPoint (x • Secp256k1.gen) (K.coordOf (K.mMN (K.gOut j₂))) = K.cInOf (K.mMN (K.gOut j₂)) →
        K.P.trace (encodeSecpPoint (x • Secp256k1.gen)) (.gate (K.zMN (K.gOut j₂))) = !cz₂ → K.Cmat.eval (encodeSecpPoint (x • Secp256k1.gen)) j₂ = !maj₂) :=
    fun x hx => ⟨(hamn₂ x hx).1, (hamn₂ x hx).2.2.1⟩
  -- Helper: a Type-P gate u_p kills ANY distinct gate u_t (Type P or Type N, not in B_opp) with same (e, ce)!
  have hP_kills : ∀ (u_p u_t : Fin s) (j_p j_t : Fin 256) (cz_p maj_p cy_p cz_t maj_t cy_t majz_t : Bool),
      u_p ∈ K.A_MN_0A → u_t ∈ K.A_MN_0A → u_p = K.gOut j_p → u_t = K.gOut j_t → j_p ≠ j_t →
      K.yUOf (K.zMN u_t) ∉ K.U →
      (K.leftChild (K.zMN u_t) = K.yUOf (K.zMN u_t) ∨ K.rightChild (K.zMN u_t) = K.yUOf (K.zMN u_t)) →
      ¬ (K.yUOf (K.zMN u_t) ∈ K.S_1A ∧ K.coordOf (K.yUOf (K.zMN u_t)) = K.coordOf (K.mMN u_t) ∧
         K.cInOf (K.yUOf (K.zMN u_t)) = !(K.cInOf (K.mMN u_t))) →
      (∀ x : ZMod Secp256k1.n, x ≠ 0 →
        (K.Cmat.eval (encodeSecpPoint (x • Secp256k1.gen)) j_p = !maj_p →
          K.P.trace (encodeSecpPoint (x • Secp256k1.gen)) (.gate e) = !ce ∧
          K.P.trace (encodeSecpPoint (x • Secp256k1.gen)) (.gate (K.zMN u_p)) = !cz_p) ∧
        (K.P.trace (encodeSecpPoint (x • Secp256k1.gen)) (.gate (K.zMN u_p)) = cz_p →
          K.Cmat.eval (encodeSecpPoint (x • Secp256k1.gen)) j_p = maj_p) ∧
        (encodeSecpPoint (x • Secp256k1.gen) (K.coordOf (K.mMN u_p)) = K.cInOf (K.mMN u_p) →
          K.P.trace (encodeSecpPoint (x • Secp256k1.gen)) (.gate (K.zMN u_p)) = !cz_p →
          K.Cmat.eval (encodeSecpPoint (x • Secp256k1.gen)) j_p = !maj_p)) →
      (∀ x : ZMod Secp256k1.n, x ≠ 0 →
        (K.P.trace (encodeSecpPoint (x • Secp256k1.gen)) (.gate (K.zMN u_t)) = cz_t → K.Cmat.eval (encodeSecpPoint (x • Secp256k1.gen)) j_t = maj_t) ∧
        (K.Cmat.eval (encodeSecpPoint (x • Secp256k1.gen)) j_t = !maj_t → K.P.trace (encodeSecpPoint (x • Secp256k1.gen)) (.gate (K.zMN u_t)) = !cz_t) ∧
        (encodeSecpPoint (x • Secp256k1.gen) (K.coordOf (K.mMN u_t)) = K.cInOf (K.mMN u_t) →
          K.P.trace (encodeSecpPoint (x • Secp256k1.gen)) (.gate (K.zMN u_t)) = !cz_t → K.Cmat.eval (encodeSecpPoint (x • Secp256k1.gen)) j_t = !maj_t)) →
      (∀ xb : Fin 513 → Bool, K.P.trace xb (.gate (K.zMN u_t)) = !majz_t ↔
        (K.P.trace xb (.gate e) = !ce ∧ K.P.trace xb (.gate (K.yUOf (K.zMN u_t))) = !cy_t)) →
      False := by
    intro u_p u_t j_p j_t cz_p maj_p _ cz_t maj_t cy_t majz_t hup hut rfl rfl hjpt hyt_nU hyt_ch hyt_nopp hpp htt hspt
    set yt := K.yUOf (K.zMN (K.gOut j_t))
    have hmp1A := (Finset.mem_sdiff.mp (K.amn_spec (Finset.mem_filter.mp hup).1).1).1
    have hmt1A := (Finset.mem_sdiff.mp (K.amn_spec (Finset.mem_filter.mp hut).1).1).1
    have hap1 : 1 ≤ (K.coordOf (K.mMN (K.gOut j_p))).val := (K.i1a_spec hmp1A).1
    have hat1 : 1 ≤ (K.coordOf (K.mMN (K.gOut j_t))).val := (K.i1a_spec hmt1A).1
    have htt2 : ∀ x : ZMod Secp256k1.n, x ≠ 0 →
        (K.P.trace (encodeSecpPoint (x • Secp256k1.gen)) (.gate (K.zMN (K.gOut j_t))) = cz_t → K.Cmat.eval (encodeSecpPoint (x • Secp256k1.gen)) j_t = maj_t) ∧
        (encodeSecpPoint (x • Secp256k1.gen) (K.coordOf (K.mMN (K.gOut j_t))) = K.cInOf (K.mMN (K.gOut j_t)) →
          K.P.trace (encodeSecpPoint (x • Secp256k1.gen)) (.gate (K.zMN (K.gOut j_t))) = !cz_t → K.Cmat.eval (encodeSecpPoint (x • Secp256k1.gen)) j_t = !maj_t) :=
      fun x hx => ⟨(htt x hx).1, (htt x hx).2.2⟩
    by_cases hmzt : majz_t = cz_t
    · rcases K.amn_0a_child_mem hut hyt_ch with hy2A | hyZP | hy1A | hyU
      · exact absurd (K.amn_0a_i2a_child hut rfl htt2 (i0_ctrl_p8 hspt).2 hy2A).1 (by rw [hmzt]; cases cz_t <;> decide)
      · obtain ⟨u', j', cy', maj', _, rfl, hread', hsp'⟩ := K.pzr_ctrl hyZP
        obtain ⟨hne', hcy_eq⟩ := K.amn_0a_pzr_child hut hyt_ch rfl htt2 (i0_ctrl_p8 hspt).2 hyZP rfl hread' (fun x hx => (hsp' x hx).2)
        have hjt' : j_t ≠ j' := fun h => hne' (congrArg K.gOut h.symm)
        by_cases hjp' : j_p = j'
        · subst hjp'
          have hyt_eq : yt = K.zMN (K.gOut j_p) := by
            have hni : yt ∉ K.I_1A := by
              have hN : yt ∈ K.I_non1A := by
                rcases Finset.mem_union.mp hyZP with hZ | hP
                · exact (Finset.mem_sdiff.mp (K.c5_pnn.2.1 hZ)).1
                · exact (Finset.mem_sdiff.mp (K.c5_pnn.2.2.1 hP)).1
              intro h1A; rcases Finset.mem_union.mp hN with h1L | h0
              · have ha := (Finset.mem_filter.mp h1A).2.2; unfold isAndTypeB2Op at ha; simp [(Finset.mem_filter.mp h1L).2.2] at ha
              · have h1 := (Finset.mem_filter.mp h1A).2.1; have h0' := (Finset.mem_filter.mp h0).2; omega
            rcases (Finset.mem_filter.mp (Finset.mem_filter.mp hup).1).2 with ⟨hL, _⟩ | ⟨hL, hR⟩
            · rcases hread' with h | h
              · exact absurd (h ▸ hL) hni
              · dsimp only [zMN]; split_ifs; exact h.symm
            · rcases hread' with h | h
              · dsimp only [zMN]; split_ifs; exact h.symm
              · exact absurd (h ▸ hR) hni
          have hcz_eq : cy_t = cz_p := by
            by_contra hnc; have hnot : (!cy_t) = cz_p := (bool_eq_not_of_ne_p8 (Ne.symm hnc)).symm
            obtain ⟨k, hlo, hhi, hk1, hk2⟩ := all4_output_pair_p8 j_p j_t hjpt (!maj_p) (!maj_t)
            have hne0 := zmod_ne_zero_of_unique_range_p8 hlo hhi
            have hyv := ((hspt _).mp (hmzt.symm ▸ (htt _ hne0).2.1 (by rw [exact_b2_eval_at_unique_p8 K.Cmat K.hCmat hlo hhi j_t, hk2]))).2
            have hf := (hpp _ hne0).2.1 (by rw [← hyt_eq]; exact hyv.trans hnot)
            rw [exact_b2_eval_at_unique_p8 K.Cmat K.hCmat hlo hhi j_p, hk1] at hf; cases maj_p <;> cases hf
          exact out_coord_cannot_force_output_p8 K.Cmat K.hCmat j_p j_t hjpt (K.coordOf (K.mMN (K.gOut j_p))) hap1 (!maj_t) (K.cInOf (K.mMN (K.gOut j_p))) (!maj_p)
            fun x hx hmt hxp => (hpp x hx).2.2 hxp (by rw [← hyt_eq, ← hcz_eq]; exact ((hspt _).mp (hmzt.symm ▸ (htt x hx).2.1 hmt)).2)
        · exact two_out_coord_cannot_force_output_p8 K.Cmat K.hCmat j_t j_p j' (Ne.symm hjpt) hjt' hjp' (K.coordOf (K.mMN (K.gOut j_t))) hat1
            (!maj_p) (!maj') (K.cInOf (K.mMN (K.gOut j_t))) (!maj_t) fun x hx hmp hm' hxt =>
            (htt x hx).2.2 hxt (by rw [← hmzt]; exact (hspt _).mpr ⟨((hpp x hx).1 hmp).1, hcy_eq ▸ (hsp' x hx).2 hm'⟩)
      · obtain ⟨hmy', hnMM⟩ := (K.amn_0a_i1a_child hut rfl htt2 (i0_ctrl_p8 hspt).2 hy1A).1 hmzt
        have hyS : yt ∈ K.S_1A := Finset.mem_sdiff.mpr ⟨hy1A, fun h => hnMM (Finset.mem_union_right _ h)⟩
        by_cases hceq : K.coordOf yt = K.coordOf (K.mMN (K.gOut j_t))
        · have hpeq : K.cInOf yt = K.cInOf (K.mMN (K.gOut j_t)) := bool_eq_of_ne_not_p8 fun h => hyt_nopp ⟨hyS, hceq, h⟩
          exact out_coord_cannot_force_output_p8 K.Cmat K.hCmat j_t j_p (Ne.symm hjpt) (K.coordOf (K.mMN (K.gOut j_t))) hat1 (!maj_p) (K.cInOf (K.mMN (K.gOut j_t))) (!maj_t)
            fun x hx hmp hxt => (htt x hx).2.2 hxt (by rw [← hmzt]; exact (hspt _).mpr ⟨((hpp x hx).1 hmp).1, (K.i1a_ctrl_in hy1A _ (by rw [hceq, hpeq]; exact hxt)).trans hmy'⟩)
        · exact out_pair_coord_cannot_force_output_p8 K.Cmat K.hCmat j_t j_p (Ne.symm hjpt) (K.coordOf yt) (K.coordOf (K.mMN (K.gOut j_t))) (K.i1a_spec hy1A).1 hat1 hceq
            (!maj_p) (K.cInOf yt) (K.cInOf (K.mMN (K.gOut j_t))) (!maj_t) fun x hx hmp hxy hxt =>
            (htt x hx).2.2 hxt (by rw [← hmzt]; exact (hspt _).mpr ⟨((hpp x hx).1 hmp).1, (K.i1a_ctrl_in hy1A _ hxy).trans hmy'⟩)
      · exact hyt_nU hyU
    · have hmzt' : majz_t = !cz_t := bool_eq_not_of_ne_p8 hmzt
      rcases K.amn_0a_child_mem hut hyt_ch with hy2A | hyZP | hy1A | hyU
      · obtain ⟨_, hy_xa, _⟩ := K.amn_0a_i2a_child hut rfl htt2 (i0_ctrl_p8 hspt).2 hy2A
        exact out_coord_cannot_force_output_p8 K.Cmat K.hCmat j_t j_p (Ne.symm hjpt) (K.coordOf (K.mMN (K.gOut j_t))) hat1 (!maj_p) (K.cInOf (K.mMN (K.gOut j_t))) maj_t
          fun x hx hmp hxt => (htt x hx).1 (by have h := (hspt _).mpr ⟨((hpp x hx).1 hmp).1, hy_xa _ hxt⟩; rw [hmzt', Bool.not_not] at h; exact h)
      · obtain ⟨u', j', cy', maj', _, rfl, hread', hsp'⟩ := K.pzr_ctrl hyZP
        obtain ⟨hne', hcy_eq⟩ := K.amn_0a_pzr_child hut hyt_ch rfl htt2 (i0_ctrl_p8 hspt).2 hyZP rfl hread' (fun x hx => (hsp' x hx).2)
        have hjt' : j_t ≠ j' := fun h => hne' (congrArg K.gOut h.symm)
        by_cases hjp' : j_p = j'
        · subst hjp'
          have hyt_eq : yt = K.zMN (K.gOut j_p) := by
            have hni : yt ∉ K.I_1A := by
              have hN : yt ∈ K.I_non1A := by
                rcases Finset.mem_union.mp hyZP with hZ | hP
                · exact (Finset.mem_sdiff.mp (K.c5_pnn.2.1 hZ)).1
                · exact (Finset.mem_sdiff.mp (K.c5_pnn.2.2.1 hP)).1
              intro h1A; rcases Finset.mem_union.mp hN with h1L | h0
              · have ha := (Finset.mem_filter.mp h1A).2.2; unfold isAndTypeB2Op at ha; simp [(Finset.mem_filter.mp h1L).2.2] at ha
              · have h1 := (Finset.mem_filter.mp h1A).2.1; have h0' := (Finset.mem_filter.mp h0).2; omega
            rcases (Finset.mem_filter.mp (Finset.mem_filter.mp hup).1).2 with ⟨hL, _⟩ | ⟨hL, hR⟩
            · rcases hread' with h | h
              · exact absurd (h ▸ hL) hni
              · dsimp only [zMN]; split_ifs; exact h.symm
            · rcases hread' with h | h
              · dsimp only [zMN]; split_ifs; exact h.symm
              · exact absurd (h ▸ hR) hni
          have hcz_eq : cy_t = cz_p := by
            by_contra hnc; have hnot : (!cz_p) = cy_t := (bool_eq_not_of_ne_p8 hnc).symm
            exact out_coord_cannot_force_output_p8 K.Cmat K.hCmat j_t j_p (Ne.symm hjpt) (K.coordOf (K.mMN (K.gOut j_t))) hat1 (!maj_p) (K.cInOf (K.mMN (K.gOut j_t))) (!maj_t)
              fun x hx hmp hxt => (htt x hx).2.2 hxt (((i0_ctrl_p8 hspt).2 _ (by rw [hyt_eq]; exact ((hpp x hx).1 hmp).2.trans hnot)).trans hmzt')
          obtain ⟨k, hlo, hhi, hkp, hkt⟩ := all4_output_pair_p8 j_p j_t hjpt (!maj_p) (!maj_t)
          have hne0 := zmod_ne_zero_of_unique_range_p8 hlo hhi
          have ⟨hev, hzp⟩ := (hpp _ hne0).1 (by rw [exact_b2_eval_at_unique_p8 K.Cmat K.hCmat hlo hhi j_p, hkp])
          have hf := (htt _ hne0).1 (by have h := (hspt _).mpr ⟨hev, by rw [hyt_eq, hcz_eq]; exact hzp⟩; rw [hmzt', Bool.not_not] at h; exact h)
          rw [exact_b2_eval_at_unique_p8 K.Cmat K.hCmat hlo hhi j_t, hkt] at hf; cases maj_t <;> cases hf
        · obtain ⟨k, hlo, hhi, hkt, hkp, hk'⟩ := all8_output_triple_p8 j_t j_p j' (Ne.symm hjpt) hjt' hjp' (!maj_t) (!maj_p) (!maj')
          have hne0 := zmod_ne_zero_of_unique_range_p8 hlo hhi
          have hev := ((hpp _ hne0).1 (by rw [exact_b2_eval_at_unique_p8 K.Cmat K.hCmat hlo hhi j_p, hkp])).1
          have hyv := hcy_eq ▸ (hsp' _ hne0).2 (by rw [exact_b2_eval_at_unique_p8 K.Cmat K.hCmat hlo hhi j', hk'])
          have hf := (htt _ hne0).1 (by have h := (hspt _).mpr ⟨hev, hyv⟩; rw [hmzt', Bool.not_not] at h; exact h)
          rw [exact_b2_eval_at_unique_p8 K.Cmat K.hCmat hlo hhi j_t, hkt] at hf; cases maj_t <;> cases hf
      · have h1a := K.amn_0a_i1a_child hut rfl htt2 (i0_ctrl_p8 hspt).2 hy1A
        by_cases hmy : K.majOf yt = cy_t
        · obtain ⟨hc, hp, hnMM⟩ := h1a.2.1 hmzt' hmy
          exact hyt_nopp ⟨Finset.mem_sdiff.mpr ⟨hy1A, fun h => hnMM (Finset.mem_union_right _ h)⟩, hc, hp⟩
        · have hmy' : K.majOf yt = !cy_t := bool_eq_not_of_ne_p8 hmy
          exact out_coord_cannot_force_output_p8 K.Cmat K.hCmat j_t j_p (Ne.symm hjpt) (K.coordOf yt) (K.i1a_spec hy1A).1 (!maj_p) (K.cInOf yt) maj_t
            fun x hx hmp hxy => (htt x hx).1 (by have h := (hspt _).mpr ⟨((hpp x hx).1 hmp).1, (K.i1a_ctrl_in hy1A _ hxy).trans hmy'⟩; rw [hmzt', Bool.not_not] at h; exact h)
      · exact hyt_nU hyU
  -- Case 1: u₁ is Type P → kills u₂!
  by_cases hmz1 : majz₁ = cz₁
  · exfalso; exact hP_kills (K.gOut j₁) (K.gOut j₂) j₁ j₂ cz₁ maj₁ cy₁ cz₂ maj₂ cy₂ majz₂ hu₁ hu₂ rfl rfl hjne hy₂nU hy₂_ch h2_not_opp
      (fun x hx => ⟨fun hm => ⟨((hsp₁ _).mp (hmz1.symm ▸ (hamn₁ x hx).2.1 hm)).1, (hamn₁ x hx).2.1 hm⟩, (hamn₁ x hx).1, (hamn₁ x hx).2.2.1⟩)
      (fun x hx => ⟨(hamn₂ x hx).1, (hamn₂ x hx).2.1, (hamn₂ x hx).2.2.1⟩) hsp₂'
  -- Case 2: u₂ is Type P → kills u₁!
  by_cases hmz2 : majz₂ = cz₂
  · exfalso; exact hP_kills (K.gOut j₂) (K.gOut j₁) j₂ j₁ cz₂ maj₂ cy₂ cz₁ maj₁ cy₁ majz₁ hu₂ hu₁ rfl rfl (Ne.symm hjne) hy₁nU hy₁_ch h1_not_opp
      (fun x hx => ⟨fun hm => ⟨((hsp₂' _).mp (hmz2.symm ▸ (hamn₂ x hx).2.1 hm)).1, (hamn₂ x hx).2.1 hm⟩, (hamn₂ x hx).1, (hamn₂ x hx).2.2.1⟩)
      (fun x hx => ⟨(hamn₁ x hx).1, (hamn₁ x hx).2.1, (hamn₁ x hx).2.2.1⟩) hsp₁
  -- Case 3: Both u₁, u₂ are Type N!
  have hmz1' : majz₁ = !cz₁ := bool_eq_not_of_ne_p8 hmz1
  have hmz2' : majz₂ = !cz₂ := bool_eq_not_of_ne_p8 hmz2
  -- Helper: Type N gate u_a forces e = !ce via (k_{j_a} = maj_a ∧ x_{a_a} = cIn_a), killing u_b unless y_b = zMN u_a OR (y_b ∈ I_1A ∧ opp to m_a)!
  have hN_step : ∀ (u_a u_b : Fin s) (j_a j_b : Fin 256) (cz_a maj_a cz_b maj_b cy_b majz_b : Bool),
      u_a ∈ K.A_MN_0A → u_b ∈ K.A_MN_0A → u_a = K.gOut j_a → u_b = K.gOut j_b → j_a ≠ j_b →
      majz_b = !cz_b → K.yUOf (K.zMN u_b) ∉ K.U →
      (K.leftChild (K.zMN u_b) = K.yUOf (K.zMN u_b) ∨ K.rightChild (K.zMN u_b) = K.yUOf (K.zMN u_b)) →
      ¬ (K.yUOf (K.zMN u_b) ∈ K.S_1A ∧ K.coordOf (K.yUOf (K.zMN u_b)) = K.coordOf (K.mMN u_b) ∧
         K.cInOf (K.yUOf (K.zMN u_b)) = !(K.cInOf (K.mMN u_b))) →
      (∀ x : ZMod Secp256k1.n, x ≠ 0 →
        encodeSecpPoint (x • Secp256k1.gen) (K.coordOf (K.mMN u_a)) = K.cInOf (K.mMN u_a) →
        K.Cmat.eval (encodeSecpPoint (x • Secp256k1.gen)) j_a = maj_a →
        K.P.trace (encodeSecpPoint (x • Secp256k1.gen)) (.gate e) = !ce) →
      (∀ x : ZMod Secp256k1.n, x ≠ 0 →
        (K.P.trace (encodeSecpPoint (x • Secp256k1.gen)) (.gate (K.zMN u_b)) = cz_b → K.Cmat.eval (encodeSecpPoint (x • Secp256k1.gen)) j_b = maj_b) ∧
        (encodeSecpPoint (x • Secp256k1.gen) (K.coordOf (K.mMN u_b)) = K.cInOf (K.mMN u_b) →
          K.P.trace (encodeSecpPoint (x • Secp256k1.gen)) (.gate (K.zMN u_b)) = !cz_b → K.Cmat.eval (encodeSecpPoint (x • Secp256k1.gen)) j_b = !maj_b)) →
      (∀ xb : Fin 513 → Bool, K.P.trace xb (.gate (K.zMN u_b)) = !majz_b ↔
        (K.P.trace xb (.gate e) = !ce ∧ K.P.trace xb (.gate (K.yUOf (K.zMN u_b))) = !cy_b)) →
      K.yUOf (K.zMN u_b) = K.zMN u_a ∨
      (K.yUOf (K.zMN u_b) ∈ K.I_1A ∧ K.coordOf (K.yUOf (K.zMN u_b)) = K.coordOf (K.mMN u_a) ∧
        K.cInOf (K.yUOf (K.zMN u_b)) = !(K.cInOf (K.mMN u_a))) := by
    intro u_a u_b j_a j_b cz_a maj_a cz_b maj_b cy_b majz_b hua hub rfl rfl hjab hmzb hyb_nU hyb_ch hyb_nopp hfa hbb hspb
    set yb := K.yUOf (K.zMN (K.gOut j_b))
    have haa1 : 1 ≤ (K.coordOf (K.mMN (K.gOut j_a))).val := (K.i1a_spec (Finset.mem_sdiff.mp (K.amn_spec (Finset.mem_filter.mp hua).1).1).1).1
    rcases K.amn_0a_child_mem hub hyb_ch with hy2A | hyZP | hy1A | hyU
    · exfalso; obtain ⟨_, hy_xa, d, cd, hd1, hda, hy_xd⟩ := K.amn_0a_i2a_child hub rfl hbb (i0_ctrl_p8 hspb).2 hy2A
      by_cases hda_eq : d = K.coordOf (K.mMN (K.gOut j_a))
      · have hmb_ne_ma : K.coordOf (K.mMN (K.gOut j_b)) ≠ K.coordOf (K.mMN (K.gOut j_a)) := fun h => hda (hda_eq.trans h.symm)
        exact out_pair_coord_cannot_force_output_p8 K.Cmat K.hCmat j_b j_a (Ne.symm hjab)
          (K.coordOf (K.mMN (K.gOut j_a))) (K.coordOf (K.mMN (K.gOut j_b))) haa1 (K.i1a_spec (Finset.mem_sdiff.mp (K.amn_spec (Finset.mem_filter.mp hub).1).1).1).1 (Ne.symm hmb_ne_ma)
          maj_a (K.cInOf (K.mMN (K.gOut j_a))) (K.cInOf (K.mMN (K.gOut j_b))) maj_b fun x hx hma hxa hxb =>
          (hbb x hx).1 (by have h := (hspb _).mpr ⟨hfa x hx hxa hma, hy_xa _ hxb⟩; rw [hmzb, Bool.not_not] at h; exact h)
      · exact out_pair_coord_cannot_force_output_p8 K.Cmat K.hCmat j_b j_a (Ne.symm hjab)
          (K.coordOf (K.mMN (K.gOut j_a))) d haa1 hd1 (Ne.symm hda_eq) maj_a (K.cInOf (K.mMN (K.gOut j_a))) cd maj_b
          fun x hx hma hxa hxd => (hbb x hx).1 (by have h := (hspb _).mpr ⟨hfa x hx hxa hma, hy_xd _ hxd⟩; rw [hmzb, Bool.not_not] at h; exact h)
    · obtain ⟨u', j', cy', maj', _, rfl, hread', hsp'⟩ := K.pzr_ctrl hyZP
      obtain ⟨hne', hcy_eq⟩ := K.amn_0a_pzr_child hub hyb_ch rfl hbb (i0_ctrl_p8 hspb).2 hyZP rfl hread' (fun x hx => (hsp' x hx).2)
      have hjb' : j_b ≠ j' := fun h => hne' (congrArg K.gOut h.symm)
      by_cases hja' : j_a = j'
      · subst hja'; left
        have hni : yb ∉ K.I_1A := by
          have hN : yb ∈ K.I_non1A := by
            rcases Finset.mem_union.mp hyZP with hZ | hP
            · exact (Finset.mem_sdiff.mp (K.c5_pnn.2.1 hZ)).1
            · exact (Finset.mem_sdiff.mp (K.c5_pnn.2.2.1 hP)).1
          intro h1A; rcases Finset.mem_union.mp hN with h1L | h0
          · have ha := (Finset.mem_filter.mp h1A).2.2; unfold isAndTypeB2Op at ha; simp [(Finset.mem_filter.mp h1L).2.2] at ha
          · have h1 := (Finset.mem_filter.mp h1A).2.1; have h0' := (Finset.mem_filter.mp h0).2; omega
        rcases (Finset.mem_filter.mp (Finset.mem_filter.mp hua).1).2 with ⟨hL, _⟩ | ⟨hL, hR⟩
        · rcases hread' with h | h
          · exact absurd (h ▸ hL) hni
          · dsimp only [zMN]; split_ifs; exact h.symm
        · rcases hread' with h | h
          · dsimp only [zMN]; split_ifs; exact h.symm
          · exact absurd (h ▸ hR) hni
      · exfalso
        exact two_out_coord_cannot_force_output_p8 K.Cmat K.hCmat j_b j_a j' (Ne.symm hjab) hjb' hja' (K.coordOf (K.mMN (K.gOut j_a))) haa1
          maj_a (!maj') (K.cInOf (K.mMN (K.gOut j_a))) maj_b fun x hx hma hm' hxa =>
          (hbb x hx).1 (by have h := (hspb _).mpr ⟨hfa x hx hxa hma, hcy_eq ▸ (hsp' x hx).2 hm'⟩; rw [hmzb, Bool.not_not] at h; exact h)
    · have h1a := K.amn_0a_i1a_child hub rfl hbb (i0_ctrl_p8 hspb).2 hy1A
      by_cases hmy : K.majOf yb = cy_b
      · exfalso; obtain ⟨hc, hp, hnMM⟩ := h1a.2.1 hmzb hmy
        exact hyb_nopp ⟨Finset.mem_sdiff.mpr ⟨hy1A, fun h => hnMM (Finset.mem_union_right _ h)⟩, hc, hp⟩
      · have hmy' : K.majOf yb = !cy_b := bool_eq_not_of_ne_p8 hmy
        right; refine ⟨hy1A, ?_⟩
        by_cases hceq : K.coordOf yb = K.coordOf (K.mMN (K.gOut j_a))
        · refine ⟨hceq, ?_⟩; by_contra hnp
          have hpeq : K.cInOf yb = K.cInOf (K.mMN (K.gOut j_a)) := bool_eq_of_ne_not_p8 hnp
          exact out_coord_cannot_force_output_p8 K.Cmat K.hCmat j_b j_a (Ne.symm hjab) (K.coordOf (K.mMN (K.gOut j_a))) haa1 maj_a (K.cInOf (K.mMN (K.gOut j_a))) maj_b
            fun x hx hma hxa => (hbb x hx).1 (by have h := (hspb _).mpr ⟨hfa x hx hxa hma, (K.i1a_ctrl_in hy1A _ (by rw [hceq, hpeq]; exact hxa)).trans hmy'⟩; rw [hmzb, Bool.not_not] at h; exact h)
        · exfalso
          exact out_pair_coord_cannot_force_output_p8 K.Cmat K.hCmat j_b j_a (Ne.symm hjab) (K.coordOf (K.mMN (K.gOut j_a))) (K.coordOf yb) haa1 (K.i1a_spec hy1A).1 (Ne.symm hceq)
            maj_a (K.cInOf (K.mMN (K.gOut j_a))) (K.cInOf yb) maj_b fun x hx hma hxa hxy =>
            (hbb x hx).1 (by have h := (hspb _).mpr ⟨hfa x hx hxa hma, (K.i1a_ctrl_in hy1A _ hxy).trans hmy'⟩; rw [hmzb, Bool.not_not] at h; exact h)
    · exfalso; exact hyb_nU hyU
  have hf1 : ∀ x : ZMod Secp256k1.n, x ≠ 0 → encodeSecpPoint (x • Secp256k1.gen) (K.coordOf (K.mMN (K.gOut j₁))) = K.cInOf (K.mMN (K.gOut j₁)) →
      K.Cmat.eval (encodeSecpPoint (x • Secp256k1.gen)) j₁ = maj₁ → K.P.trace (encodeSecpPoint (x • Secp256k1.gen)) (.gate e) = !ce :=
    fun x hx hxa hm => ((hsp₁ _).mp (by rw [hmz1', Bool.not_not]; exact (hamn₁ x hx).2.2.2 hxa hm)).1
  have hf2 : ∀ x : ZMod Secp256k1.n, x ≠ 0 → encodeSecpPoint (x • Secp256k1.gen) (K.coordOf (K.mMN (K.gOut j₂))) = K.cInOf (K.mMN (K.gOut j₂)) →
      K.Cmat.eval (encodeSecpPoint (x • Secp256k1.gen)) j₂ = maj₂ → K.P.trace (encodeSecpPoint (x • Secp256k1.gen)) (.gate e) = !ce :=
    fun x hx hxa hm => ((hsp₂' _).mp (by rw [hmz2', Bool.not_not]; exact (hamn₂ x hx).2.2.2 hxa hm)).1
  rcases hN_step (K.gOut j₁) (K.gOut j₂) j₁ j₂ cz₁ maj₁ cz₂ maj₂ cy₂ majz₂ hu₁ hu₂ rfl rfl hjne hmz2' hy₂nU hy₂_ch h2_not_opp hf1 h2_hamn2 hsp₂' with h2eq | h2i1a
  · exact Or.inl h2eq
  · rcases hN_step (K.gOut j₂) (K.gOut j₁) j₂ j₁ cz₂ maj₂ cz₁ maj₁ cy₁ majz₁ hu₂ hu₁ rfl rfl (Ne.symm hjne) hmz1' hy₁nU hy₁_ch h1_not_opp hf2 h1_hamn2 hsp₁ with h1eq | h1i1a
    · exact Or.inr (Or.inl h1eq)
    · -- Also check y₁ ∉ L_MM ∪ R_MM (if we later find cIn y₁ = !cIn m₁, wait: we can prove y₁ ∉ L_MM ∪ R_MM only if cIn y₁ ≠ cIn m₁,
      -- so instead just return `y₁ ∈ K.L_MM ∪ K.R_MM → K.cInOf y₁ = K.cInOf (K.mMN u₁)`!)
      have hy1_mm : y₁ ∈ K.L_MM ∪ K.R_MM → K.cInOf y₁ = K.cInOf (K.mMN (K.gOut j₁)) := by
        intro hMM
        have h1a := K.amn_0a_i1a_child hu₁ rfl h1_hamn2 (i0_ctrl_p8 hsp₁).2 h1i1a.1
        by_cases hmy : K.majOf y₁ = cy₁
        · exact absurd hMM (h1a.2.1 hmz1' hmy).2.2
        · exact (h1a.2.2 hmz1' (bool_eq_not_of_ne_p8 hmy) hMM).2
      -- Wait: let's return `y₁ ∈ K.L_MM ∪ K.R_MM → K.cInOf y₁ = K.cInOf (K.mMN u₁)` in the signature!
      exact Or.inr (Or.inr ⟨h2i1a.1, h2i1a.2.1, h2i1a.2.2, h1i1a.1, h1i1a.2.1, h1i1a.2.2, hy1_mm⟩)

private theorem amn_0a_bound {s : ℕ} (K : P8Ctx s) :
    (K.A_MN_0A \ K.Z_4).card ≤
      2 * K.R_1 + K.R_1 * (K.R_1 + 1) / 2 +
      (if K.R_1 = 0 then 0 else ((K.R_1 + 1) / 2) * ((K.R_1 + 2) / 2)) +
      4 * K.U.card + 2 * K.R_1 * K.U.card := by
  let A_rem := K.A_MN_0A \ K.Z_4
  let isOpp : Fin s → Fin s → Prop := fun u y =>
    y ∈ K.S_1A ∧ K.coordOf y = K.coordOf (K.mMN u) ∧ K.cInOf y = !(K.cInOf (K.mMN u))
  have hisOpp_mem : ∀ u ∈ K.A_MN, ∀ y, isOpp u y → y ∈ K.S_opp_coll := fun u hu y ⟨hyS, hc, hp⟩ => by
    have hmS := (K.amn_spec hu).1
    exact Finset.mem_filter.mpr ⟨hyS, K.mMN u, hmS, hc.symm, by rw [hp, Bool.not_not]⟩
  let B_coll2 := A_rem.filter fun u =>
    K.leftChild (K.zMN u) ∈ K.S_1A ∧ K.rightChild (K.zMN u) ∈ K.S_1A ∧
    K.coordOf (K.leftChild (K.zMN u)) = K.coordOf (K.rightChild (K.zMN u))
  let B_opp := (A_rem \ B_coll2).filter fun u =>
    (isOpp u (K.leftChild (K.zMN u)) ∧ K.rightChild (K.zMN u) ∈ K.U) ∨
    (isOpp u (K.rightChild (K.zMN u)) ∧ K.leftChild (K.zMN u) ∈ K.U)
  let B_coll1 := (A_rem \ (B_coll2 ∪ B_opp)).filter fun u =>
    K.leftChild (K.zMN u) ∉ K.U ∧ K.rightChild (K.zMN u) ∉ K.U
  let B_e0 := A_rem \ (B_coll2 ∪ B_opp ∪ B_coll1)
  have hcover : A_rem ⊆ B_coll2 ∪ B_opp ∪ B_coll1 ∪ B_e0 := fun u hu => by
    by_cases h1 : u ∈ B_coll2 ∪ B_opp ∪ B_coll1
    · exact Finset.mem_union_left _ h1
    · exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨hu, h1⟩)
  have hsum_le : A_rem.card ≤ B_coll2.card + B_opp.card + B_coll1.card + B_e0.card := by
    calc A_rem.card
        ≤ (B_coll2 ∪ B_opp ∪ B_coll1 ∪ B_e0).card := Finset.card_le_card hcover
      _ ≤ (B_coll2 ∪ B_opp ∪ B_coll1).card + B_e0.card := Finset.card_union_le _ _
      _ ≤ (B_coll2 ∪ B_opp).card + B_coll1.card + B_e0.card := by have := Finset.card_union_le (B_coll2 ∪ B_opp) B_coll1; omega
      _ ≤ B_coll2.card + B_opp.card + B_coll1.card + B_e0.card := by have := Finset.card_union_le B_coll2 B_opp; omega
  -- 1. B_coll2.card ≤ P_all.card + P_opp.card:
  have hB_coll2 : B_coll2.card ≤ K.P_all.card + K.P_opp.card := by
    let kZ : Fin s → Fin s × Fin s := fun u => minMaxPairP8 (K.leftChild (K.zMN u)) (K.rightChild (K.zMN u))
    have hk_mem : ∀ u ∈ B_coll2, kZ u ∈ K.P_all := by
      intro u hu; rcases Finset.mem_filter.mp hu with ⟨huR, hLS, hRS, hceq⟩
      have hz0A := (Finset.mem_filter.mp (Finset.mem_sdiff.mp huR).1).2
      have hne := (K.i0a_spec hz0A).2.2.1
      have hpm := minMaxPairP8_mem hLS hRS hne
      rcases Finset.mem_filter.mp hpm with ⟨hprod, hlt⟩
      refine Finset.mem_filter.mpr ⟨hprod, hlt, ?_⟩
      dsimp only [kZ, minMaxPairP8]; split_ifs <;> [exact hceq; exact hceq.symm]
    rw [Finset.card_eq_sum_card_fiberwise (f := kZ) (s := B_coll2) (t := K.P_all) hk_mem]
    have hP_sub : K.P_opp ⊆ K.P_all := fun p hp => by
      rcases Finset.mem_filter.mp hp with ⟨h1, h2, h3, _⟩; exact Finset.mem_filter.mpr ⟨h1, h2, h3⟩
    have hfib : ∀ p ∈ K.P_all, (B_coll2.filter fun u => kZ u = p).card ≤ if p ∈ K.P_opp then 2 else 1 := by
      intro p hp
      split_ifs with hpo
      · by_contra hgt
        obtain ⟨u₁, hu₁, u₂, hu₂, u₃, hu₃, h12, h13, h23⟩ := Finset.two_lt_card.mp (by omega : 2 < (B_coll2.filter fun u => kZ u = p).card)
        rcases Finset.mem_filter.mp hu₁ with ⟨h1B, hk1⟩; rcases Finset.mem_filter.mp hu₂ with ⟨h2B, hk2⟩; rcases Finset.mem_filter.mp hu₃ with ⟨h3B, hk3⟩
        have h12p := (K.amn_0a_same_pair_opp_m (Finset.mem_sdiff.mp (Finset.mem_filter.mp h1B).1).1 (Finset.mem_sdiff.mp (Finset.mem_filter.mp h2B).1).1 h12 (hk1.trans hk2.symm)).2
        have h13p := (K.amn_0a_same_pair_opp_m (Finset.mem_sdiff.mp (Finset.mem_filter.mp h1B).1).1 (Finset.mem_sdiff.mp (Finset.mem_filter.mp h3B).1).1 h13 (hk1.trans hk3.symm)).2
        have h23p := (K.amn_0a_same_pair_opp_m (Finset.mem_sdiff.mp (Finset.mem_filter.mp h2B).1).1 (Finset.mem_sdiff.mp (Finset.mem_filter.mp h3B).1).1 h23 (hk2.trans hk3.symm)).2
        rw [h23p, Bool.not_not] at h12p; rw [h13p] at h12p
        cases h3 : K.cInOf (K.mMN u₃) <;> rw [h3] at h12p <;> cases h12p
      · -- p ∈ P_all \ P_opp => K.cInOf p.1 = K.cInOf p.2 => every u in fiber has K.cInOf (K.mMN u) = !(K.cInOf p.1)!
        have hp_same : K.cInOf p.1 = K.cInOf p.2 := by
          by_contra hnp; rcases Finset.mem_filter.mp hp with ⟨hprod, hlt, hceq⟩
          exact hpo (Finset.mem_filter.mpr ⟨hprod, hlt, hceq, hnp⟩)
        have hm_pol : ∀ u ∈ B_coll2, kZ u = p → K.cInOf (K.mMN u) = !(K.cInOf p.1) := by
          intro u huB hku
          rcases Finset.mem_filter.mp huB with ⟨huR, hLS, hRS, hceqLR⟩
          have hu0A := (Finset.mem_sdiff.mp huR).1
          rcases Finset.mem_filter.mp hu0A with ⟨huMN, hz0A⟩
          obtain ⟨hmS, _, j, cz, majOut, rfl, hamn⟩ := K.amn_spec huMN
          obtain ⟨_, _, _, _, _, cL, cR, majz, hzsp⟩ := K.i0a_spec hz0A
          have hL1A := (Finset.mem_sdiff.mp hLS).1; have hR1A := (Finset.mem_sdiff.mp hRS).1
          have hL_p : K.coordOf (K.leftChild (K.zMN (K.gOut j))) = K.coordOf p.1 ∧
                      K.cInOf (K.leftChild (K.zMN (K.gOut j))) = K.cInOf p.1 ∧
                      K.cInOf (K.rightChild (K.zMN (K.gOut j))) = K.cInOf p.1 := by
            dsimp only [kZ, minMaxPairP8] at hku; split_ifs at hku
            · have h1 := congrArg Prod.fst hku; have h2 := congrArg Prod.snd hku; dsimp at h1 h2
              exact ⟨congrArg K.coordOf h1, congrArg K.cInOf h1, (congrArg K.cInOf h2).trans hp_same.symm⟩
            · have h1 := congrArg Prod.fst hku; have h2 := congrArg Prod.snd hku; dsimp at h1 h2
              exact ⟨hceqLR.trans (congrArg K.coordOf h1), (congrArg K.cInOf h2).trans hp_same.symm, congrArg K.cInOf h1⟩
          have hamn2 : ∀ x : ZMod Secp256k1.n, x ≠ 0 →
              (K.P.trace (encodeSecpPoint (x • Secp256k1.gen)) (.gate (K.zMN (K.gOut j))) = cz → K.Cmat.eval (encodeSecpPoint (x • Secp256k1.gen)) j = majOut) ∧
              (encodeSecpPoint (x • Secp256k1.gen) (K.coordOf (K.mMN (K.gOut j))) = K.cInOf (K.mMN (K.gOut j)) →
                K.P.trace (encodeSecpPoint (x • Secp256k1.gen)) (.gate (K.zMN (K.gOut j))) = !cz → K.Cmat.eval (encodeSecpPoint (x • Secp256k1.gen)) j = !majOut) :=
            fun x hx => ⟨(hamn x hx).1, (hamn x hx).2.2.1⟩
          have h1aL := K.amn_0a_i1a_child hu0A rfl hamn2 (i0_ctrl_p8 hzsp).1 hL1A
          have h1aR := K.amn_0a_i1a_child hu0A rfl hamn2 (i0_ctrl_p8 hzsp).2 hR1A
          have hLa1 : 1 ≤ (K.coordOf (K.leftChild (K.zMN (K.gOut j)))).val := (K.i1a_spec hL1A).1
          have hma1 : 1 ≤ (K.coordOf (K.mMN (K.gOut j))).val := (K.i1a_spec (Finset.mem_sdiff.mp hmS).1).1
          by_cases hmz : majz = cz
          · obtain ⟨hmL, _⟩ := h1aL.1 hmz; obtain ⟨hmR, _⟩ := h1aR.1 hmz
            by_cases hcm : K.coordOf (K.leftChild (K.zMN (K.gOut j))) = K.coordOf (K.mMN (K.gOut j))
            · by_contra hnp
              have hpeq : K.cInOf (K.mMN (K.gOut j)) = K.cInOf p.1 := bool_eq_of_ne_not_p8 hnp
              exact single_coord_cannot_force_output_p8 K.Cmat K.hCmat j (K.coordOf (K.mMN (K.gOut j))) hma1 (K.cInOf (K.mMN (K.gOut j))) (!majOut)
                fun x hx hxa => (hamn x hx).2.2.1 hxa (by
                  rw [← hmz]; exact (hzsp _).mpr
                    ⟨(K.i1a_ctrl_in hL1A _ (by rw [hcm, hL_p.2.1, ← hpeq]; exact hxa)).trans hmL,
                     (K.i1a_ctrl_in hR1A _ (by rw [← hceqLR, hcm, hL_p.2.2, ← hpeq]; exact hxa)).trans hmR⟩)
            · exfalso
              exact pair_coord_cannot_force_output_p8 K.Cmat K.hCmat j (K.coordOf (K.leftChild (K.zMN (K.gOut j)))) (K.coordOf (K.mMN (K.gOut j)))
                hLa1 hma1 hcm (K.cInOf p.1) (K.cInOf (K.mMN (K.gOut j))) (!majOut) fun x hx hxL hxm =>
                (hamn x hx).2.2.1 hxm (by
                  rw [← hmz]; exact (hzsp _).mpr
                    ⟨(K.i1a_ctrl_in hL1A _ (by rw [hL_p.2.1]; exact hxL)).trans hmL,
                     (K.i1a_ctrl_in hR1A _ (by rw [← hceqLR, hL_p.2.2]; exact hxL)).trans hmR⟩)
          · have hmz' : majz = !cz := bool_eq_not_of_ne_p8 hmz
            by_cases hmL : K.majOf (K.leftChild (K.zMN (K.gOut j))) = cL
            · have hpL := (h1aL.2.1 hmz' hmL).2.1; rw [hL_p.2.1] at hpL; rw [hpL, Bool.not_not]
            · by_cases hmR : K.majOf (K.rightChild (K.zMN (K.gOut j))) = cR
              · have hpR := (h1aR.2.1 hmz' hmR).2.1; rw [hL_p.2.2] at hpR; rw [hpR, Bool.not_not]
              · exfalso
                exact single_coord_cannot_force_output_p8 K.Cmat K.hCmat j (K.coordOf (K.leftChild (K.zMN (K.gOut j)))) hLa1 (K.cInOf p.1) majOut
                  fun x hx hxL => (hamn x hx).1 (by
                    have h := (hzsp _).mpr
                      ⟨(K.i1a_ctrl_in hL1A _ (by rw [hL_p.2.1]; exact hxL)).trans (bool_eq_not_of_ne_p8 hmL),
                       (K.i1a_ctrl_in hR1A _ (by rw [← hceqLR, hL_p.2.2]; exact hxL)).trans (bool_eq_not_of_ne_p8 hmR)⟩
                    rw [hmz', Bool.not_not] at h; exact h)
        by_contra hgt
        obtain ⟨u₁, hu₁, u₂, hu₂, h12⟩ := Finset.one_lt_card.mp (by omega : 1 < (B_coll2.filter fun u => kZ u = p).card)
        rcases Finset.mem_filter.mp hu₁ with ⟨h1B, hk1⟩; rcases Finset.mem_filter.mp hu₂ with ⟨h2B, hk2⟩
        have hop := (K.amn_0a_same_pair_opp_m (Finset.mem_sdiff.mp (Finset.mem_filter.mp h1B).1).1 (Finset.mem_sdiff.mp (Finset.mem_filter.mp h2B).1).1 h12 (hk1.trans hk2.symm)).2
        rw [hm_pol u₁ h1B hk1, hm_pol u₂ h2B hk2, Bool.not_not] at hop
        cases h1 : K.cInOf p.1 <;> rw [h1] at hop <;> cases hop
    calc ∑ p ∈ K.P_all, (B_coll2.filter fun u => kZ u = p).card
        ≤ ∑ p ∈ K.P_all, (if p ∈ K.P_opp then 2 else 1) := Finset.sum_le_sum hfib
      _ = ∑ p ∈ K.P_all, (1 + if p ∈ K.P_opp then 1 else 0) := Finset.sum_congr rfl fun p _ => by split_ifs <;> rfl
      _ = K.P_all.card + (K.P_all.filter fun p => p ∈ K.P_opp).card := by rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, mul_one, ← Finset.card_filter]
      _ = K.P_all.card + K.P_opp.card := by
          congr 1; congr 1; ext p; simp only [Finset.mem_filter]; exact ⟨fun h => h.2, fun h => ⟨hP_sub h, h⟩⟩
  -- 2. B_opp.card ≤ S_opp_coll.card * U.card:
  have hB_opp : B_opp.card ≤ K.S_opp_coll.card * K.U.card := by
    let fOpp : Fin s → Fin s × Fin s := fun u =>
      if K.rightChild (K.zMN u) ∈ K.U then (K.leftChild (K.zMN u), K.rightChild (K.zMN u))
      else (K.rightChild (K.zMN u), K.leftChild (K.zMN u))
    have hmem : ∀ u ∈ B_opp, fOpp u ∈ K.S_opp_coll ×ˢ K.U := by
      intro u hu; rcases Finset.mem_filter.mp hu with ⟨huS, hLR⟩
      have hu0A := (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp huS).1).1
      have huMN := (Finset.mem_filter.mp hu0A).1
      have hnotZ4 := (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp huS).1).2
      rcases hLR with ⟨hoL, hRU⟩ | ⟨hoR, hLU⟩
      · dsimp only [fOpp]; simp only [hRU, ↓reduceIte]
        exact Finset.mem_product.mpr ⟨hisOpp_mem u huMN _ hoL, hRU⟩
      · have hRnU : K.rightChild (K.zMN u) ∉ K.U := fun hRU => hnotZ4 (Finset.mem_filter.mpr ⟨hu0A, hLU, hRU⟩)
        dsimp only [fOpp]; simp only [hRnU, ↓reduceIte]
        exact Finset.mem_product.mpr ⟨hisOpp_mem u huMN _ hoR, hLU⟩
    have hinj : Set.InjOn fOpp B_opp := by
      intro u₁ hu₁ u₂ hu₂ heq; by_contra hne
      rcases Finset.mem_filter.mp hu₁ with ⟨hu₁S, hLR₁⟩; rcases Finset.mem_filter.mp hu₂ with ⟨hu₂S, hLR₂⟩
      have hu₁0A := (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp hu₁S).1).1
      have hu₂0A := (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp hu₂S).1).1
      have hnotZ4₁ := (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp hu₁S).1).2
      have hnotZ4₂ := (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp hu₂S).1).2
      have h1_pair : minMaxPairP8 (K.leftChild (K.zMN u₁)) (K.rightChild (K.zMN u₁)) = minMaxPairP8 (fOpp u₁).1 (fOpp u₁).2 ∧
                     K.cInOf (fOpp u₁).1 = !(K.cInOf (K.mMN u₁)) := by
        rcases hLR₁ with ⟨hoL, hRU⟩ | ⟨hoR, hLU⟩
        · have hf1 : fOpp u₁ = (K.leftChild (K.zMN u₁), K.rightChild (K.zMN u₁)) := by
            dsimp only [fOpp]; split_ifs; rfl
          rw [hf1]; exact ⟨rfl, hoL.2.2⟩
        · have hRnU : K.rightChild (K.zMN u₁) ∉ K.U := fun hRU => hnotZ4₁ (Finset.mem_filter.mpr ⟨hu₁0A, hLU, hRU⟩)
          have hf1 : fOpp u₁ = (K.rightChild (K.zMN u₁), K.leftChild (K.zMN u₁)) := by
            dsimp only [fOpp]; split_ifs; rfl
          rw [hf1]; refine ⟨?_, hoR.2.2⟩
          have hneLR := (K.i0a_spec (Finset.mem_filter.mp hu₁0A).2).2.2.1
          unfold minMaxPairP8; split_ifs with h1 h2 h2
          · exfalso; exact lt_asymm h1 h2
          · rfl
          · rfl
          · exfalso; exact hneLR (le_antisymm (le_of_not_gt h2) (le_of_not_gt h1))
      have h2_pair : minMaxPairP8 (K.leftChild (K.zMN u₂)) (K.rightChild (K.zMN u₂)) = minMaxPairP8 (fOpp u₂).1 (fOpp u₂).2 ∧
                     K.cInOf (fOpp u₂).1 = !(K.cInOf (K.mMN u₂)) := by
        rcases hLR₂ with ⟨hoL, hRU⟩ | ⟨hoR, hLU⟩
        · have hf2 : fOpp u₂ = (K.leftChild (K.zMN u₂), K.rightChild (K.zMN u₂)) := by
            dsimp only [fOpp]; split_ifs; rfl
          rw [hf2]; exact ⟨rfl, hoL.2.2⟩
        · have hRnU : K.rightChild (K.zMN u₂) ∉ K.U := fun hRU => hnotZ4₂ (Finset.mem_filter.mpr ⟨hu₂0A, hLU, hRU⟩)
          have hf2 : fOpp u₂ = (K.rightChild (K.zMN u₂), K.leftChild (K.zMN u₂)) := by
            dsimp only [fOpp]; split_ifs; rfl
          rw [hf2]; refine ⟨?_, hoR.2.2⟩
          have hneLR := (K.i0a_spec (Finset.mem_filter.mp hu₂0A).2).2.2.1
          unfold minMaxPairP8; split_ifs with h1 h2 h2
          · exfalso; exact lt_asymm h1 h2
          · rfl
          · rfl
          · exfalso; exact hneLR (le_antisymm (le_of_not_gt h2) (le_of_not_gt h1))
      have hsame : minMaxPairP8 (K.leftChild (K.zMN u₁)) (K.rightChild (K.zMN u₁)) =
                   minMaxPairP8 (K.leftChild (K.zMN u₂)) (K.rightChild (K.zMN u₂)) := by
        rw [h1_pair.1, h2_pair.1, heq]
      have hopp := (K.amn_0a_same_pair_opp_m hu₁0A hu₂0A hne hsame).2
      have h12 : K.cInOf (K.mMN u₁) = K.cInOf (K.mMN u₂) := by
        have h := congrArg (fun p => K.cInOf p.1) heq; rw [h1_pair.2, h2_pair.2] at h
        simpa using congrArg Bool.not h
      rw [h12] at hopp; cases c2 : K.cInOf (K.mMN u₂) <;> rw [c2] at hopp <;> cases hopp
    have hle := Finset.card_le_card_of_injOn fOpp (fun u hu => hmem u hu) hinj
    rwa [Finset.card_product] at hle
  -- 3. B_coll1.card ≤ S_opp_coll.card:
  have hB_coll1 : B_coll1.card ≤ K.S_opp_coll.card := by
    let fC1 : Fin s → Fin s := fun u =>
      if K.leftChild (K.zMN u) ∈ K.S_1A ∧ K.coordOf (K.leftChild (K.zMN u)) = K.coordOf (K.mMN u) ∧
         K.cInOf (K.leftChild (K.zMN u)) = !(K.cInOf (K.mMN u))
      then K.leftChild (K.zMN u) else K.rightChild (K.zMN u)
    have hC1_spec : ∀ u ∈ B_coll1,
        isOpp u (fC1 u) ∧
        ((K.leftChild (K.zMN u) = fC1 u ∧ K.rightChild (K.zMN u) ∉ K.U ∧
          (K.rightChild (K.zMN u) ∈ K.S_1A → K.coordOf (K.rightChild (K.zMN u)) ≠ K.coordOf (fC1 u))) ∨
         (K.rightChild (K.zMN u) = fC1 u ∧ K.leftChild (K.zMN u) ∉ K.U ∧
          (K.leftChild (K.zMN u) ∈ K.S_1A → K.coordOf (K.leftChild (K.zMN u)) ≠ K.coordOf (fC1 u)))) := by
      intro u hu; rcases Finset.mem_filter.mp hu with ⟨huS, hLnU, hRnU⟩
      have huR := (Finset.mem_sdiff.mp huS).1
      have hnotC2 : u ∉ B_coll2 := fun h => (Finset.mem_sdiff.mp huS).2 (Finset.mem_union_left _ h)
      have hu0A := (Finset.mem_sdiff.mp huR).1
      rcases K.amn_0a_nonU_pair_classify hu0A hLnU hRnU with hboth | hLopp | hRopp
      · exact absurd (Finset.mem_filter.mpr ⟨huR, hboth⟩) hnotC2
      · have hfc : fC1 u = K.leftChild (K.zMN u) := by dsimp only [fC1]; split_ifs; rfl
        rw [hfc]
        refine ⟨hLopp, Or.inl ⟨rfl, hRnU, fun hRS hc => hnotC2 (Finset.mem_filter.mpr ⟨huR, hLopp.1, hRS, hc.symm⟩)⟩⟩
      · by_cases hLopp : K.leftChild (K.zMN u) ∈ K.S_1A ∧ K.coordOf (K.leftChild (K.zMN u)) = K.coordOf (K.mMN u) ∧
            K.cInOf (K.leftChild (K.zMN u)) = !(K.cInOf (K.mMN u))
        · have hfc : fC1 u = K.leftChild (K.zMN u) := by dsimp only [fC1]; split_ifs; rfl
          rw [hfc]
          refine ⟨hLopp, Or.inl ⟨rfl, hRnU, fun hRS hc => hnotC2 (Finset.mem_filter.mpr ⟨huR, hLopp.1, hRS, hc.symm⟩)⟩⟩
        · have hfc : fC1 u = K.rightChild (K.zMN u) := by dsimp only [fC1]; split_ifs; rfl
          rw [hfc]
          refine ⟨hRopp, Or.inr ⟨rfl, hLnU, fun hLS hc => hnotC2 (Finset.mem_filter.mpr ⟨huR, hLS, hRopp.1, hc⟩)⟩⟩
    refine Finset.card_le_card_of_injOn fC1 (fun u hu => hisOpp_mem u (Finset.mem_filter.mp (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp (Finset.mem_filter.mp hu).1).1).1).1 _ (hC1_spec u hu).1) ?_
    intro u₁ hu₁ u₂ hu₂ heq; by_contra hne
    have h1 := hC1_spec u₁ hu₁; have h2 := hC1_spec u₂ hu₂
    have hu₁0A := (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp (Finset.mem_filter.mp hu₁).1).1).1
    have hu₂0A := (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp (Finset.mem_filter.mp hu₂).1).1).1
    rw [heq] at h1
    exact K.amn_0a_bcoll1_inj_contra hu₁0A hu₂0A hne h2.1.1 h1.2 h2.2 ⟨h1.1.2.1, h1.1.2.2⟩ ⟨h2.1.2.1, h2.1.2.2⟩
  -- 4. B_e0.card ≤ 4 * U.card:
  have hB_e0 : B_e0.card ≤ 4 * K.U.card := by
    let T_U : Finset (Fin s × Bool) := K.U ×ˢ Finset.univ
    let fU : Fin s → Fin s × Bool := fun u => (K.eUOf (K.zMN u), K.ceUOf (K.zMN u))
    have hBe0_props : ∀ u ∈ B_e0,
        u ∈ K.A_MN_0A ∧ K.eUOf (K.zMN u) ∈ K.U ∧ K.yUOf (K.zMN u) ∉ K.U ∧ ¬ isOpp u (K.yUOf (K.zMN u)) := by
      intro u hu; rcases Finset.mem_sdiff.mp hu with ⟨huR, hun⟩
      have hu0A := (Finset.mem_sdiff.mp huR).1; have hnZ4 := (Finset.mem_sdiff.mp huR).2
      have hnC2 : u ∉ B_coll2 := fun h => hun (Finset.mem_union_left _ (Finset.mem_union_left _ h))
      have hnOpp : u ∉ B_opp := fun h => hun (Finset.mem_union_left _ (Finset.mem_union_right _ h))
      have hnC1 : u ∉ B_coll1 := fun h => hun (Finset.mem_union_right _ h)
      by_cases hLU : K.leftChild (K.zMN u) ∈ K.U
      · have hRnU : K.rightChild (K.zMN u) ∉ K.U := fun hRU => hnZ4 (Finset.mem_filter.mpr ⟨hu0A, hLU, hRU⟩)
        refine ⟨hu0A, by simp [eUOf, hLU], by simp [yUOf, hLU, hRnU], fun ho => ?_⟩
        simp only [yUOf, hLU, ↓reduceIte] at ho
        exact hnOpp (Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨huR, hnC2⟩, Or.inr ⟨ho, hLU⟩⟩)
      · have hRU : K.rightChild (K.zMN u) ∈ K.U := by
          by_contra hRnU
          exact hnC1 (Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨huR, fun h => by rcases Finset.mem_union.mp h with h1 | h2 <;> [exact hnC2 h1; exact hnOpp h2]⟩, hLU, hRnU⟩)
        refine ⟨hu0A, by simp [eUOf, hLU, hRU], by simp [yUOf, hLU], fun ho => ?_⟩
        simp only [yUOf, hLU, ↓reduceIte] at ho
        exact hnOpp (Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨huR, hnC2⟩, Or.inl ⟨ho, hRU⟩⟩)
    have hfib2 : ∀ p ∈ T_U, (B_e0.filter fun u => fU u = p).card ≤ 2 := by
      intro p _; by_contra hgt
      obtain ⟨a, ha, b, hb, c, hc, hab, hac, hbc⟩ := Finset.two_lt_card.mp (by omega : 2 < (B_e0.filter fun u => fU u = p).card)
      -- Order {a, b, c} by zMN!
      have hsort : ∃ u₁ u₂ u₃ : Fin s,
          u₁ ∈ B_e0 ∧ fU u₁ = p ∧ u₂ ∈ B_e0 ∧ fU u₂ = p ∧ u₃ ∈ B_e0 ∧ fU u₃ = p ∧
          u₁ ≠ u₂ ∧ u₁ ≠ u₃ ∧ u₂ ≠ u₃ ∧ (K.zMN u₁).val < (K.zMN u₂).val ∧ (K.zMN u₂).val < (K.zMN u₃).val := by
        have hlt_ne : ∀ x y : Fin s, x ∈ B_e0 → y ∈ B_e0 → x ≠ y → (K.zMN x).val < (K.zMN y).val ∨ (K.zMN y).val < (K.zMN x).val := by
          intro x y hx hy hne
          have hzx_ne : K.zMN x ≠ K.zMN y := fun he => hne (K.zMN_inj (Finset.mem_filter.mp (hBe0_props x hx).1).1 (Finset.mem_filter.mp (hBe0_props y hy).1).1 he)
          rcases lt_or_gt_of_ne hzx_ne with h | h <;> [exact Or.inl h; exact Or.inr h]
        rcases Finset.mem_filter.mp ha with ⟨haB, hfa⟩; rcases Finset.mem_filter.mp hb with ⟨hbB, hfb⟩; rcases Finset.mem_filter.mp hc with ⟨hcB, hfc⟩
        rcases hlt_ne a b haB hbB hab with h1 | h1 <;> rcases hlt_ne b c hbB hcB hbc with h2 | h2 <;> rcases hlt_ne a c haB hcB hac with h3 | h3
        · exact ⟨a, b, c, haB, hfa, hbB, hfb, hcB, hfc, hab, hac, hbc, h1, h2⟩
        · omega
        · exact ⟨a, c, b, haB, hfa, hcB, hfc, hbB, hfb, hac, hab, Ne.symm hbc, h3, h2⟩
        · exact ⟨c, a, b, hcB, hfc, haB, hfa, hbB, hfb, Ne.symm hac, Ne.symm hbc, hab, h3, h1⟩
        · exact ⟨b, a, c, hbB, hfb, haB, hfa, hcB, hfc, Ne.symm hab, hbc, hac, h1, h3⟩
        · exact ⟨b, c, a, hbB, hfb, hcB, hfc, haB, hfa, hbc, Ne.symm hab, Ne.symm hac, h2, h3⟩
        · omega
        · exact ⟨c, b, a, hcB, hfc, hbB, hfb, haB, hfa, Ne.symm hbc, Ne.symm hac, Ne.symm hab, h2, h1⟩
      obtain ⟨u₁, u₂, u₃, h1B, hf1, h2B, hf2, h3B, hf3, h12, h13, h23, hlt12, hlt23⟩ := hsort
      obtain ⟨hu₁0A, he₁, hy₁nU, hnopp₁⟩ := hBe0_props u₁ h1B
      obtain ⟨hu₂0A, he₂, hy₂nU, hnopp₂⟩ := hBe0_props u₂ h2B
      obtain ⟨hu₃0A, he₃, hy₃nU, hnopp₃⟩ := hBe0_props u₃ h3B
      have hy_lt : ∀ u ∈ B_e0, (K.yUOf (K.zMN u)).val < (K.zMN u).val := fun u hu => by
        have hsp := K.i0a_spec (Finset.mem_filter.mp (hBe0_props u hu).1).2
        dsimp only [yUOf]; split_ifs <;> [exact hsp.2.2.2.2.1; exact hsp.2.2.2.1]
      have h13_r := K.amn_0a_be0_pair_rule hu₁0A hu₃0A h13 he₁ hy₁nU he₃ hy₃nU
        (congrArg Prod.fst (hf1.trans hf3.symm)) (congrArg Prod.snd (hf1.trans hf3.symm)) hnopp₁ hnopp₃
      have h23_r := K.amn_0a_be0_pair_rule hu₂0A hu₃0A h23 he₂ hy₂nU he₃ hy₃nU
        (congrArg Prod.fst (hf2.trans hf3.symm)) (congrArg Prod.snd (hf2.trans hf3.symm)) hnopp₂ hnopp₃
      have h12_r := K.amn_0a_be0_pair_rule hu₁0A hu₂0A h12 he₁ hy₁nU he₂ hy₂nU
        (congrArg Prod.fst (hf1.trans hf2.symm)) (congrArg Prod.snd (hf1.trans hf2.symm)) hnopp₁ hnopp₂
      have hy1_ne_z3 : K.yUOf (K.zMN u₁) ≠ K.zMN u₃ := fun h => by have := hy_lt u₁ h1B; rw [h] at this; omega
      have hy2_ne_z3 : K.yUOf (K.zMN u₂) ≠ K.zMN u₃ := fun h => by have := hy_lt u₂ h2B; rw [h] at this; omega
      have hy1_ne_z2 : K.yUOf (K.zMN u₁) ≠ K.zMN u₂ := fun h => by have := hy_lt u₁ h1B; rw [h] at this; omega
      have hz_not_1A : ∀ u ∈ B_e0, K.zMN u ∉ K.I_1A := fun u hu h1A => by
        have h0A := (Finset.mem_filter.mp (hBe0_props u hu).1).2
        have h0 := (Finset.mem_filter.mp h0A).2.1; have h1 := (Finset.mem_filter.mp h1A).2.1; omega
      rcases h13_r with hy3_z1 | hy1_z3 | ⟨hy3_1A, hcy3_1, hpy3_1, hy1_1A, hcy1_3, hpy1_3, hy1_mm⟩
      · rcases h23_r with hy3_z2 | hy2_z3 | ⟨hy3_1A, _, _, _, _, _, _⟩
        · have heq := hy3_z1.symm.trans hy3_z2; rw [heq] at hlt12; exact lt_irrefl _ hlt12
        · exact hy2_ne_z3 hy2_z3
        · exact hz_not_1A u₁ h1B (hy3_z1 ▸ hy3_1A)
      · exact hy1_ne_z3 hy1_z3
      · rcases h23_r with hy3_z2 | hy2_z3 | ⟨_, hcy3_2, hpy3_2, hy2_1A, _, _, _⟩
        · exact hz_not_1A u₂ h2B (hy3_z2 ▸ hy3_1A)
        · exact hy2_ne_z3 hy2_z3
        · rcases h12_r with hy2_z1 | hy1_z2 | ⟨_, _, _, _, hcy1_2, hpy1_2, _⟩
          · exact hz_not_1A u₁ h1B (hy2_z1 ▸ hy2_1A)
          · exact hy1_ne_z2 hy1_z2
          · have hcm12 : K.coordOf (K.mMN u₁) = K.coordOf (K.mMN u₂) := hcy3_1.symm.trans hcy3_2
            have hpm12 : K.cInOf (K.mMN u₁) = K.cInOf (K.mMN u₂) := by
              have h := hpy3_1.symm.trans hpy3_2
              simpa using congrArg Bool.not h
            have hcy1_1 : K.coordOf (K.yUOf (K.zMN u₁)) = K.coordOf (K.mMN u₁) := hcy1_2.trans hcm12.symm
            have hpy1_1 : K.cInOf (K.yUOf (K.zMN u₁)) = !(K.cInOf (K.mMN u₁)) := hpy1_2.trans (congrArg Bool.not hpm12.symm)
            have hy1S : K.yUOf (K.zMN u₁) ∈ K.S_1A := Finset.mem_sdiff.mpr ⟨hy1_1A, fun hR => by
              have h := hy1_mm (Finset.mem_union_right _ hR); rw [hpy1_1] at h
              cases c1 : K.cInOf (K.mMN u₁) <;> rw [c1] at h <;> cases h⟩
            exact hnopp₁ ⟨hy1S, hcy1_1, hpy1_1⟩
    have hle := card_le_mul_of_fiber_le_p8 B_e0 T_U fU 2 (fun u hu => Finset.mem_product.mpr ⟨(hBe0_props u hu).2.1, Finset.mem_univ _⟩) hfib2
    rw [Finset.card_product, Finset.card_univ, Fintype.card_bool] at hle; omega
  have hsc := K.s_coll_bounds
  have h1 : B_coll1.card ≤ 2 * K.R_1 := le_trans hB_coll1 hsc.2.1
  have h2 : B_coll2.card ≤ K.R_1 * (K.R_1 + 1) / 2 + (if K.R_1 = 0 then 0 else ((K.R_1 + 1) / 2) * ((K.R_1 + 2) / 2)) :=
    le_trans hB_coll2 (Nat.add_le_add hsc.2.2.1 hsc.2.2.2)
  have h3 : B_opp.card ≤ 2 * K.R_1 * K.U.card := le_trans hB_opp (Nat.mul_le_mul_right _ hsc.2.1)
  change A_rem.card ≤ _
  omega

private def majOutOf {s : ℕ} (K : P8Ctx s) (j : Fin 256) : Bool :=
  xor (K.neg j) (andTypeTripleP8 (K.P.lines (K.gOut j)).op).2.2

private theorem aout_canon {s : ℕ} (K : P8Ctx s) {j : Fin 256} (hu : K.gOut j ∈ K.A_out) :
    let t := andTypeTripleP8 (K.P.lines (K.gOut j)).op
    ∀ x : ZMod Secp256k1.n, x ≠ 0 →
      (K.Cmat.eval (encodeSecpPoint (x • Secp256k1.gen)) j = !(K.majOutOf j) ↔
        (K.P.trace (encodeSecpPoint (x • Secp256k1.gen)) (.gate (K.leftChild (K.gOut j))) = !t.1 ∧
         K.P.trace (encodeSecpPoint (x • Secp256k1.gen)) (.gate (K.rightChild (K.gOut j))) = !t.2.1)) ∧
      (K.P.trace (encodeSecpPoint (x • Secp256k1.gen)) (.gate (K.leftChild (K.gOut j))) = t.1 →
        K.Cmat.eval (encodeSecpPoint (x • Secp256k1.gen)) j = K.majOutOf j) ∧
      (K.P.trace (encodeSecpPoint (x • Secp256k1.gen)) (.gate (K.rightChild (K.gOut j))) = t.2.1 →
        K.Cmat.eval (encodeSecpPoint (x • Secp256k1.gen)) j = K.majOutOf j) := by
  have hand := (Finset.mem_filter.mp hu).2
  have hmin := andTypeTripleP8_spec hand
  obtain ⟨hL, hR, _⟩ := K.aout_children_gates (K.gOut j) hu
  dsimp only
  intro x hx
  have htr := K.htrace_out x hx j; rw [B2Program.trace_gate, K.P.eval_eq_lines, hL, hR] at htr
  set t := andTypeTripleP8 (K.P.lines (K.gOut j)).op
  refine ⟨⟨fun hm => (hmin _ _).mp (by rw [htr, hm]; unfold majOutOf; cases K.neg j <;> cases t.2.2 <;> rfl),
    fun hp => by
      have hop := (hmin _ _).mpr hp; rw [hop] at htr; unfold majOutOf
      generalize K.neg j = bneg at htr ⊢; generalize t.2.2 = bmaj at htr ⊢
      generalize K.Cmat.eval (encodeSecpPoint (x • Secp256k1.gen)) j = ev at htr ⊢
      cases bneg <;> cases bmaj <;> cases ev <;> first | rfl | cases htr⟩,
    fun hvL => by rw [hvL, andType_ctrl_left_p6 hmin] at htr; exact (bool_xor_eq_iff (K.neg j) _ t.2.2).mp htr.symm,
    fun hvR => by rw [hvR, andType_ctrl_right_p6 hmin] at htr; exact (bool_xor_eq_iff (K.neg j) _ t.2.2).mp htr.symm⟩

private theorem pzr_ctrl_canon {s : ℕ} (K : P8Ctx s) {y : Fin s} (hy : y ∈ K.Z_MN ∪ K.P_NN)
    (u_avoid : Fin s) (havoid : K.leftChild u_avoid = y ∨ K.rightChild u_avoid = y → y ∈ K.H) :
    ∃ (j' : Fin 256) (cy' : Bool),
      K.gOut j' ∈ K.A_out ∧ K.gOut j' ≠ u_avoid ∧ (K.leftChild (K.gOut j') = y ∨ K.rightChild (K.gOut j') = y) ∧
      ∀ x : ZMod Secp256k1.n, x ≠ 0 →
        (K.P.trace (encodeSecpPoint (x • Secp256k1.gen)) (.gate y) = cy' →
          K.Cmat.eval (encodeSecpPoint (x • Secp256k1.gen)) j' = K.majOutOf j') ∧
        (K.Cmat.eval (encodeSecpPoint (x • Secp256k1.gen)) j' = !(K.majOutOf j') →
          K.P.trace (encodeSecpPoint (x • Secp256k1.gen)) (.gate y) = !cy') := by
  obtain ⟨u', j', _, _, hu'A, rfl, hne, hread, _⟩ := K.pzr_ctrl_avoid hy u_avoid havoid
  have hsp := K.aout_canon hu'A
  set t := andTypeTripleP8 (K.P.lines (K.gOut j')).op
  rcases hread with hL | hR
  · exact ⟨j', t.1, hu'A, hne, Or.inl hL, fun x hx =>
      ⟨fun h => (hsp x hx).2.1 (by rwa [hL]), fun hm => by rw [← hL]; exact ((hsp x hx).1.mp hm).1⟩⟩
  · exact ⟨j', t.2.1, hu'A, hne, Or.inr hR, fun x hx =>
      ⟨fun h => (hsp x hx).2.2 (by rwa [hR]), fun hm => by rw [← hR]; exact ((hsp x hx).1.mp hm).2⟩⟩

private theorem ann_hi_canon {s : ℕ} (K : P8Ctx s) {u : Fin s} (hu : u ∈ K.A_NN_hi) :
    ∃ (j : Fin 256) (ch cz : Bool), u = K.gOut j ∧
      (∀ x : ZMod Secp256k1.n, x ≠ 0 →
        (K.Cmat.eval (encodeSecpPoint (x • Secp256k1.gen)) j = !(K.majOutOf j) ↔
          (K.P.trace (encodeSecpPoint (x • Secp256k1.gen)) (.gate (K.hubNN u)) = !ch ∧
           K.P.trace (encodeSecpPoint (x • Secp256k1.gen)) (.gate (K.leafNN u)) = !cz)) ∧
        (K.P.trace (encodeSecpPoint (x • Secp256k1.gen)) (.gate (K.hubNN u)) = ch →
          K.Cmat.eval (encodeSecpPoint (x • Secp256k1.gen)) j = K.majOutOf j) ∧
        (K.P.trace (encodeSecpPoint (x • Secp256k1.gen)) (.gate (K.leafNN u)) = cz →
          K.Cmat.eval (encodeSecpPoint (x • Secp256k1.gen)) j = K.majOutOf j)) ∧
      (∀ u_sib ∈ K.A_NN, u_sib ≠ u → (K.leftChild u_sib = K.hubNN u ∨ K.rightChild u_sib = K.hubNN u) →
        ∃ j_sib : Fin 256, u_sib = K.gOut j_sib ∧ j_sib ≠ j ∧
          ∀ x : ZMod Secp256k1.n, x ≠ 0 →
            (K.Cmat.eval (encodeSecpPoint (x • Secp256k1.gen)) j_sib = !(K.majOutOf j_sib) →
              K.P.trace (encodeSecpPoint (x • Secp256k1.gen)) (.gate (K.hubNN u)) = !ch) ∧
            (K.Cmat.eval (encodeSecpPoint (x • Secp256k1.gen)) j_sib = !(K.majOutOf j_sib) →
              K.P.trace (encodeSecpPoint (x • Secp256k1.gen)) (.gate (K.leafNN u)) = !cz →
              K.Cmat.eval (encodeSecpPoint (x • Secp256k1.gen)) j = !(K.majOutOf j)) ∧
            (K.Cmat.eval (encodeSecpPoint (x • Secp256k1.gen)) j_sib = !(K.majOutOf j_sib) →
              K.Cmat.eval (encodeSecpPoint (x • Secp256k1.gen)) j = K.majOutOf j →
              K.P.trace (encodeSecpPoint (x • Secp256k1.gen)) (.gate (K.leafNN u)) = cz)) ∧
      (∃ u_sib ∈ K.A_NN, u_sib ≠ u ∧ (K.leftChild u_sib = K.hubNN u ∨ K.rightChild u_sib = K.hubNN u)) := by
  have hst := K.ann_star.2.2 u hu
  have huA := (Finset.mem_filter.mp (Finset.mem_sdiff.mp hu).1).1
  obtain ⟨_, _, _, _, j, _, _, _, rfl, _, _, hex_sib⟩ := K.ann_hi_spec hu
  have hsp := K.aout_canon huA
  set t := andTypeTripleP8 (K.P.lines (K.gOut j)).op
  have hpair : ∃ ch cz : Bool, ∀ x : ZMod Secp256k1.n, x ≠ 0 →
      (K.Cmat.eval (encodeSecpPoint (x • Secp256k1.gen)) j = !(K.majOutOf j) ↔
        (K.P.trace (encodeSecpPoint (x • Secp256k1.gen)) (.gate (K.hubNN (K.gOut j))) = !ch ∧
         K.P.trace (encodeSecpPoint (x • Secp256k1.gen)) (.gate (K.leafNN (K.gOut j))) = !cz)) ∧
      (K.P.trace (encodeSecpPoint (x • Secp256k1.gen)) (.gate (K.hubNN (K.gOut j))) = ch →
        K.Cmat.eval (encodeSecpPoint (x • Secp256k1.gen)) j = K.majOutOf j) ∧
      (K.P.trace (encodeSecpPoint (x • Secp256k1.gen)) (.gate (K.leafNN (K.gOut j))) = cz →
        K.Cmat.eval (encodeSecpPoint (x • Secp256k1.gen)) j = K.majOutOf j) := by
    rcases hst with ⟨hL, _, _, _⟩ | ⟨_, _, hL2, _⟩
    · refine ⟨t.1, t.2.1, fun x hx => ?_⟩; dsimp only [hubNN, leafNN]; split_ifs; exact hsp x hx
    · refine ⟨t.2.1, t.1, fun x hx => ?_⟩; dsimp only [hubNN, leafNN]; split_ifs
      exact ⟨(hsp x hx).1.trans and_comm, (hsp x hx).2.2, (hsp x hx).2.1⟩
  obtain ⟨ch, cz, hpair⟩ := hpair
  refine ⟨j, ch, cz, rfl, hpair, fun u_sib hus hne hread => ?_, hex_sib⟩
  have husA := (Finset.mem_filter.mp hus).1
  have huO := (Finset.mem_filter.mp husA).1; rw [K.hO_eq] at huO
  rcases Finset.mem_image.mp huO with ⟨j_sib, _, rfl⟩
  have hsps := K.aout_canon husA
  set ts := andTypeTripleP8 (K.P.lines (K.gOut j_sib)).op
  have hjne : j_sib ≠ j := fun h => hne (congrArg K.gOut h)
  have hcs : ∃ cs : Bool, ∀ x : ZMod Secp256k1.n, x ≠ 0 →
      K.Cmat.eval (encodeSecpPoint (x • Secp256k1.gen)) j_sib = !(K.majOutOf j_sib) →
      K.P.trace (encodeSecpPoint (x • Secp256k1.gen)) (.gate (K.hubNN (K.gOut j))) = !cs := by
    rcases hread with hL | hR
    · exact ⟨ts.1, fun x hx hm => by rw [← hL]; exact ((hsps x hx).1.mp hm).1⟩
    · exact ⟨ts.2.1, fun x hx hm => by rw [← hR]; exact ((hsps x hx).1.mp hm).2⟩
  obtain ⟨cs, hcs⟩ := hcs
  have hceq : ch = cs := K.hub_same_ctrl huA husA (Ne.symm hne) rfl rfl (fun x hx => (hpair x hx).2.1) hcs
  subst hceq
  refine ⟨j_sib, rfl, hjne, fun x hx => ⟨hcs x hx, fun hs hz => (hpair x hx).1.mpr ⟨hcs x hx hs, hz⟩, fun hs hm => ?_⟩⟩
  by_contra hnz
  have hbad := (hpair x hx).1.mpr ⟨hcs x hx hs, bool_eq_not_of_ne_p8 hnz⟩
  rw [hm] at hbad; cases hm0 : K.majOutOf j <;> rw [hm0] at hbad <;> cases hbad

private theorem ann_0a_bound {s : ℕ} (K : P8Ctx s) :
    (K.A_NN_hi_0A \ K.L_00).card ≤
      (if K.R_1 = 0 then 0 else ((K.R_1 + 1) / 2) * ((K.R_1 + 2) / 2)) + 2 * K.H.card + 2 * K.U.card := by
  let A_rem := K.A_NN_hi_0A \ K.L_00
  let L_O := A_rem.filter fun u => K.leftChild (K.leafNN u) ∈ K.O ∨ K.rightChild (K.leafNN u) ∈ K.O
  let A_noO := A_rem \ L_O
  -- 1. L_O.card ≤ K.H.card:
  have hLO_card : L_O.card ≤ K.H.card := by
    have hLO_spec : ∀ u ∈ L_O, ∃ y : Fin s, y ∈ K.A_NN ∧ y ≠ u ∧ y.val < u.val ∧
        (K.leftChild y = K.hubNN u ∨ K.rightChild y = K.hubNN u) ∧
        ∀ w ∈ K.A_NN, w ≠ u → (K.leftChild w = K.hubNN u ∨ K.rightChild w = K.hubNN u) → w = y := by
      intro u hu; rcases Finset.mem_filter.mp hu with ⟨huR, hO_ch⟩
      have hu0A := (Finset.mem_sdiff.mp huR).1
      rcases Finset.mem_filter.mp hu0A with ⟨huhi, hz0A⟩
      obtain ⟨j, _, cz, rfl, hpair, hsib, ⟨us, hus, hus_ne, hus_rd⟩⟩ := K.ann_hi_canon huhi
      obtain ⟨_, _, _, hyL_lt, hyR_lt, cL, cR, majz, hzsp⟩ := K.i0a_spec hz0A
      have hz_lt_u : (K.leafNN (K.gOut j)).val < (K.gOut j).val := by
        have huA := (Finset.mem_filter.mp (Finset.mem_sdiff.mp huhi).1).1
        obtain ⟨hL, hR, _⟩ := K.aout_children_gates (K.gOut j) huA
        dsimp only [leafNN]; split_ifs
        · have h := K.P.lines_right_lt (K.gOut j); rw [hR] at h; exact h
        · have h := K.P.lines_left_lt (K.gOut j); rw [hL] at h; exact h
      have hex : ∃ (y : Fin s) (cy : Bool), y ∈ K.O ∧ y.val < (K.leafNN (K.gOut j)).val ∧
          ∀ xb : Fin 513 → Bool, K.P.trace xb (.gate y) = cy → K.P.trace xb (.gate (K.leafNN (K.gOut j))) = majz := by
        rcases hO_ch with hLO | hRO
        · exact ⟨K.leftChild (K.leafNN (K.gOut j)), cL, hLO, hyL_lt, (i0_ctrl_p8 hzsp).1⟩
        · exact ⟨K.rightChild (K.leafNN (K.gOut j)), cR, hRO, hyR_lt, (i0_ctrl_p8 hzsp).2⟩
      obtain ⟨y, cy, hyO, hy_lt_z, hcy⟩ := hex
      rw [K.hO_eq] at hyO; rcases Finset.mem_image.mp hyO with ⟨j', _, rfl⟩
      have hjne : j ≠ j' := by rintro rfl; omega
      have hmz' : majz = !cz := by
        by_contra hne; have heq : majz = cz := bool_eq_of_ne_not_p8 hne
        obtain ⟨k, hlo, hhi, hkj, hkj'⟩ := all4_output_pair_p8 j j' hjne (!(K.majOutOf j)) (xor (K.neg j') cy)
        have hne0 := zmod_ne_zero_of_unique_range_p8 hlo hhi
        have htr' := K.htrace_out _ hne0 j'; rw [exact_b2_eval_at_unique_p8 K.Cmat K.hCmat hlo hhi j', hkj'] at htr'
        have hyc : K.P.trace (encodeSecpPoint ((k : ZMod Secp256k1.n) • Secp256k1.gen)) (.gate (K.gOut j')) = cy := by
          rw [htr']; cases K.neg j' <;> cases cy <;> rfl
        have hf := (hpair _ hne0).2.2 ((hcy _ hyc).trans heq)
        rw [exact_b2_eval_at_unique_p8 K.Cmat K.hCmat hlo hhi j, hkj] at hf; cases hm0 : K.majOutOf j <;> rw [hm0] at hf <;> cases hf
      have hall_sib_eq : ∀ w ∈ K.A_NN, w ≠ K.gOut j → (K.leftChild w = K.hubNN (K.gOut j) ∨ K.rightChild w = K.hubNN (K.gOut j)) → w = K.gOut j' := by
        intro w hw hwne hwrd; by_contra hwy
        obtain ⟨jw, rfl, hjwj, hspw⟩ := hsib w hw hwne hwrd
        have hjw' : jw ≠ j' := fun h => hwy (congrArg K.gOut h)
        obtain ⟨k, hlo, hhi, hkj, hkjw, hkj'⟩ := all8_output_triple_p8 j jw j' (Ne.symm hjwj) hjne hjw' (K.majOutOf j) (!(K.majOutOf jw)) (xor (K.neg j') cy)
        have hne0 := zmod_ne_zero_of_unique_range_p8 hlo hhi
        have htr' := K.htrace_out _ hne0 j'; rw [exact_b2_eval_at_unique_p8 K.Cmat K.hCmat hlo hhi j', hkj'] at htr'
        have hyc : K.P.trace (encodeSecpPoint ((k : ZMod Secp256k1.n) • Secp256k1.gen)) (.gate (K.gOut j')) = cy := by
          rw [htr']; cases K.neg j' <;> cases cy <;> rfl
        have hf := (hspw _ hne0).2.1 (by rw [exact_b2_eval_at_unique_p8 K.Cmat K.hCmat hlo hhi jw, hkjw]) ((hcy _ hyc).trans hmz')
        rw [exact_b2_eval_at_unique_p8 K.Cmat K.hCmat hlo hhi j, hkj] at hf; cases hm0 : K.majOutOf j <;> rw [hm0] at hf <;> cases hf
      have hus_eq : us = K.gOut j' := hall_sib_eq us hus hus_ne hus_rd
      exact ⟨K.gOut j', hus_eq ▸ hus, fun h => hjne (K.gOut_inj h.symm), lt_trans hy_lt_z hz_lt_u, hus_eq ▸ hus_rd, hall_sib_eq⟩
    refine Finset.card_le_card_of_injOn K.hubNN (fun u hu => (K.ann_hi_spec (Finset.mem_filter.mp (Finset.mem_sdiff.mp (Finset.mem_filter.mp hu).1).1).1).1) ?_
    intro u₁ hu₁ u₂ hu₂ hheq; by_contra hne
    obtain ⟨y₁, _, _, hy₁lt, _, hall₁⟩ := hLO_spec u₁ hu₁
    obtain ⟨y₂, _, _, hy₂lt, _, hall₂⟩ := hLO_spec u₂ hu₂
    have hu₁hi := (Finset.mem_filter.mp (Finset.mem_sdiff.mp (Finset.mem_filter.mp hu₁).1).1).1
    have hu₂hi := (Finset.mem_filter.mp (Finset.mem_sdiff.mp (Finset.mem_filter.mp hu₂).1).1).1
    have hread : ∀ u ∈ K.A_NN_hi, K.leftChild u = K.hubNN u ∨ K.rightChild u = K.hubNN u := fun u hu => by
      rcases K.ann_star.2.2 u hu with ⟨hL, _, _, _⟩ | ⟨_, _, hLn, _⟩ <;> [exact Or.inl (by dsimp only [hubNN]; split_ifs; rfl); exact Or.inr (by dsimp only [hubNN]; split_ifs; rfl)]
    have h1 : u₂ = y₁ := hall₁ u₂ (Finset.mem_sdiff.mp hu₂hi).1 (Ne.symm hne) (by rw [hheq]; exact hread u₂ hu₂hi)
    have h2 : u₁ = y₂ := hall₂ u₁ (Finset.mem_sdiff.mp hu₁hi).1 hne (by rw [← hheq]; exact hread u₁ hu₁hi)
    rw [← h1] at hy₁lt; rw [← h2] at hy₂lt; exact lt_asymm hy₁lt hy₂lt
  -- 2. Every child of leafNN u (u ∈ A_noO) lies in (Z_MN ∪ P_NN) ∪ I_1A ∪ U:
  have hchild_mem : ∀ u ∈ A_noO, ∀ y : Fin s,
      (K.leftChild (K.leafNN u) = y ∨ K.rightChild (K.leafNN u) = y) →
      y ∈ (K.Z_MN ∪ K.P_NN) ∨ y ∈ K.I_1A ∨ y ∈ K.U := by
    intro u hu y hy_ch
    rcases Finset.mem_sdiff.mp hu with ⟨huR, hunO⟩
    have hu0A := (Finset.mem_sdiff.mp huR).1
    rcases Finset.mem_filter.mp hu0A with ⟨huhi, hz0A⟩
    obtain ⟨j, _, cz, rfl, hpair, hsib, ⟨us, hus, hus_ne, hus_rd⟩⟩ := K.ann_hi_canon huhi
    obtain ⟨js, rfl, hjsj, hsps⟩ := hsib us hus hus_ne hus_rd
    obtain ⟨_, _, _, _, _, cL, cR, majz, hzsp⟩ := K.i0a_spec hz0A
    have hcy : ∃ cy : Bool, ∀ xb : Fin 513 → Bool,
        K.P.trace xb (.gate y) = cy → K.P.trace xb (.gate (K.leafNN (K.gOut j))) = majz := by
      rcases hy_ch with hL | hR
      · exact ⟨cL, fun xb hyc => (i0_ctrl_p8 hzsp).1 xb (by rwa [hL])⟩
      · exact ⟨cR, fun xb hyc => (i0_ctrl_p8 hzsp).2 xb (by rwa [hR])⟩
    obtain ⟨cy, hcy⟩ := hcy
    rcases K.gate_partition y with hyO | hy2L | hyFL | hy2A | hyZP | hy1A | hyU
    · exfalso; exact hunO (Finset.mem_filter.mpr ⟨huR, by rcases hy_ch with h | h <;> [exact Or.inl (h.symm ▸ hyO); exact Or.inr (h.symm ▸ hyO)]⟩)
    · exfalso; obtain ⟨b, c, c0, hb1, hc1, hbc, _, _, hev⟩ := K.i2l_spec hy2L
      by_cases hmz : majz = cz
      · exact pair_coord_cannot_force_output_p8 K.Cmat K.hCmat j b c hb1 hc1 hbc false (xor c0 cy) (K.majOutOf j)
          fun x hx hxb hxc => (hpair x hx).2.2 ((hcy _ (by rw [hev, hxb, hxc]; cases c0 <;> cases cy <;> rfl)).trans hmz)
      · exact out_pair_coord_cannot_force_output_p8 K.Cmat K.hCmat j js (Ne.symm hjsj) b c hb1 hc1 hbc (!(K.majOutOf js)) false (xor c0 cy) (!(K.majOutOf j))
          fun x hx hms hxb hxc => (hsps x hx).2.1 hms ((hcy _ (by rw [hev, hxb, hxc]; cases c0 <;> cases cy <;> rfl)).trans (bool_eq_not_of_ne_p8 hmz))
    · exfalso; rcases Finset.mem_image.mp hyFL with ⟨u', hu', hlc⟩
      obtain ⟨j', v', d, c', rfl, hd1, hlr', hev'⟩ := K.out_direct.2 u' hu'
      have hv'_eq : v' = y := by
        have h1 : K.lmixChild (K.gOut j') = v' := by rcases hlr' with ⟨p, q⟩ | ⟨p, q⟩ <;> simp [lmixChild, p, q]
        rw [← h1, hlc]
      subst hv'_eq
      have hne_lin : ∀ w ∈ K.A_NN, w ≠ K.gOut j' := fun w hw heq => by
        subst heq; have ha := (Finset.mem_filter.mp (Finset.mem_filter.mp hw).1).2
        have hl := (Finset.mem_filter.mp hu').2.1; unfold isAndTypeB2Op at ha; simp [hl] at ha
      have hjj' : j ≠ j' := fun h => hne_lin (K.gOut j) (Finset.mem_sdiff.mp huhi).1 (congrArg K.gOut h)
      have hjs' : js ≠ j' := fun h => hne_lin (K.gOut js) hus (congrArg K.gOut h)
      by_cases hmz : majz = cz
      · exact out_coord_cannot_force_output_p8 K.Cmat K.hCmat j j' hjj' d hd1 (xor c' cy) false (K.majOutOf j) fun x hx hj' hxd => by
          have hval := hev' x hx; rw [hj', hxd] at hval
          have hyc : K.P.trace (encodeSecpPoint (x • Secp256k1.gen)) (.gate v') = cy := by
            have hs := xor_solve_p8 hval; rw [hs]; cases c' <;> cases cy <;> decide
          exact (hpair x hx).2.2 ((hcy _ hyc).trans hmz)
      · exact two_out_coord_cannot_force_output_p8 K.Cmat K.hCmat j js j' (Ne.symm hjsj) hjj' hjs' d hd1 (!(K.majOutOf js)) (xor c' cy) false (!(K.majOutOf j))
          fun x hx hms hj' hxd => by
            have hval := hev' x hx; rw [hj', hxd] at hval
            have hyc : K.P.trace (encodeSecpPoint (x • Secp256k1.gen)) (.gate v') = cy := by
              have hs := xor_solve_p8 hval; rw [hs]; cases c' <;> cases cy <;> decide
            exact (hsps x hx).2.1 hms ((hcy _ hyc).trans (bool_eq_not_of_ne_p8 hmz))
    · exfalso; obtain ⟨b, c, cb, cc, majy, hb1, hc1, hbc, _, _, hspy, hcb, _⟩ := K.i2a_spec hy2A
      obtain ⟨vb, vc, hv⟩ : ∃ vb vc : Bool, ∀ xb : Fin 513 → Bool, xb b = vb → xb c = vc → K.P.trace xb (.gate y) = cy := by
        by_cases hmy : majy = cy
        · exact ⟨cb, false, fun xb h1 _ => (hcb xb h1).trans hmy⟩
        · exact ⟨!cb, !cc, fun xb h1 h2 => ((hspy xb).mpr ⟨h1, h2⟩).trans (bool_eq_not_of_ne_p8 (Ne.symm hmy)).symm⟩
      by_cases hmz : majz = cz
      · exact pair_coord_cannot_force_output_p8 K.Cmat K.hCmat j b c hb1 hc1 hbc vb vc (K.majOutOf j)
          fun x hx h1 h2 => (hpair x hx).2.2 ((hcy _ (hv _ h1 h2)).trans hmz)
      · exact out_pair_coord_cannot_force_output_p8 K.Cmat K.hCmat j js (Ne.symm hjsj) b c hb1 hc1 hbc (!(K.majOutOf js)) vb vc (!(K.majOutOf j))
          fun x hx hms h1 h2 => (hsps x hx).2.1 hms ((hcy _ (hv _ h1 h2)).trans (bool_eq_not_of_ne_p8 hmz))
    · exact Or.inl hyZP
    · exact Or.inr (Or.inl hy1A)
    · exact Or.inr (Or.inr hyU)
  -- Helper: child y ∈ PZR of z = leafNN u gives j' ≠ j and cy' = cy!
  have hpzr_eq : ∀ {u y : Fin s} {j js j' : Fin 256} {cz cy cy' majz : Bool},
      u ∈ K.A_NN_hi_0A → u = K.gOut j → j ≠ j' → js ≠ j →
      (∀ x : ZMod Secp256k1.n, x ≠ 0 →
        K.P.trace (encodeSecpPoint (x • Secp256k1.gen)) (.gate (K.leafNN u)) = cz → K.Cmat.eval (encodeSecpPoint (x • Secp256k1.gen)) j = K.majOutOf j) →
      (∀ x : ZMod Secp256k1.n, x ≠ 0 →
        K.Cmat.eval (encodeSecpPoint (x • Secp256k1.gen)) js = !(K.majOutOf js) →
        K.P.trace (encodeSecpPoint (x • Secp256k1.gen)) (.gate (K.leafNN u)) = !cz → K.Cmat.eval (encodeSecpPoint (x • Secp256k1.gen)) j = !(K.majOutOf j)) →
      (∀ xb : Fin 513 → Bool, K.P.trace xb (.gate y) = cy → K.P.trace xb (.gate (K.leafNN u)) = majz) →
      (∀ x : ZMod Secp256k1.n, x ≠ 0 → K.Cmat.eval (encodeSecpPoint (x • Secp256k1.gen)) j' = !(K.majOutOf j') →
        K.P.trace (encodeSecpPoint (x • Secp256k1.gen)) (.gate y) = !cy') →
      cy' = cy := by
    intro u y j js j' cz cy cy' majz _ rfl hjj' hjsj hpair_z hsps hy_ctrl hsp'
    by_contra hnc; have hnot : (!cy') = cy := (bool_eq_not_of_ne_p8 (Ne.symm hnc)).symm
    by_cases hmz : majz = cz
    · obtain ⟨k, hlo, hhi, hkj, hkj'⟩ := all4_output_pair_p8 j j' hjj' (!(K.majOutOf j)) (!(K.majOutOf j'))
      have hne0 := zmod_ne_zero_of_unique_range_p8 hlo hhi
      have hf := hpair_z _ hne0 ((hy_ctrl _ ((hsp' _ hne0 (by rw [exact_b2_eval_at_unique_p8 K.Cmat K.hCmat hlo hhi j', hkj'])).trans hnot)).trans hmz)
      rw [exact_b2_eval_at_unique_p8 K.Cmat K.hCmat hlo hhi j, hkj] at hf; cases hm0 : K.majOutOf j <;> rw [hm0] at hf <;> cases hf
    · have hmz' : majz = !cz := bool_eq_not_of_ne_p8 hmz
      by_cases hjs' : js = j'
      · subst hjs'
        obtain ⟨k, hlo, hhi, hkj, hkjs⟩ := all4_output_pair_p8 j js (Ne.symm hjsj) (K.majOutOf j) (!(K.majOutOf js))
        have hne0 := zmod_ne_zero_of_unique_range_p8 hlo hhi
        have hms : K.Cmat.eval (encodeSecpPoint ((k : ZMod Secp256k1.n) • Secp256k1.gen)) js = !(K.majOutOf js) := by
          rw [exact_b2_eval_at_unique_p8 K.Cmat K.hCmat hlo hhi js, hkjs]
        have hf := hsps _ hne0 hms ((hy_ctrl _ ((hsp' _ hne0 hms).trans hnot)).trans hmz')
        rw [exact_b2_eval_at_unique_p8 K.Cmat K.hCmat hlo hhi j, hkj] at hf; cases hm0 : K.majOutOf j <;> rw [hm0] at hf <;> cases hf
      · obtain ⟨k, hlo, hhi, hkj, hkjs, hkj'⟩ := all8_output_triple_p8 j js j' (Ne.symm hjsj) hjj' hjs' (K.majOutOf j) (!(K.majOutOf js)) (!(K.majOutOf j'))
        have hne0 := zmod_ne_zero_of_unique_range_p8 hlo hhi
        have hf := hsps _ hne0 (by rw [exact_b2_eval_at_unique_p8 K.Cmat K.hCmat hlo hhi js, hkjs])
          ((hy_ctrl _ ((hsp' _ hne0 (by rw [exact_b2_eval_at_unique_p8 K.Cmat K.hCmat hlo hhi j', hkj'])).trans hnot)).trans hmz')
        rw [exact_b2_eval_at_unique_p8 K.Cmat K.hCmat hlo hhi j, hkj] at hf; cases hm0 : K.majOutOf j <;> rw [hm0] at hf <;> cases hf
  -- Helper: child y ∈ I_1A of z = leafNN u always has majOf y = !cy AND y ∈ S_1A!
  have hi1a_ok : ∀ {u y : Fin s} {j js : Fin 256} {cz cy majz : Bool},
      u ∈ K.A_NN_hi_0A → u = K.gOut j → K.gOut js ∈ K.A_NN → js ≠ j →
      (∀ x : ZMod Secp256k1.n, x ≠ 0 →
        K.P.trace (encodeSecpPoint (x • Secp256k1.gen)) (.gate (K.leafNN u)) = cz → K.Cmat.eval (encodeSecpPoint (x • Secp256k1.gen)) j = K.majOutOf j) →
      (∀ x : ZMod Secp256k1.n, x ≠ 0 →
        K.Cmat.eval (encodeSecpPoint (x • Secp256k1.gen)) js = !(K.majOutOf js) →
        K.P.trace (encodeSecpPoint (x • Secp256k1.gen)) (.gate (K.leafNN u)) = !cz → K.Cmat.eval (encodeSecpPoint (x • Secp256k1.gen)) j = !(K.majOutOf j)) →
      (∀ xb : Fin 513 → Bool, K.P.trace xb (.gate y) = cy → K.P.trace xb (.gate (K.leafNN u)) = majz) →
      y ∈ K.I_1A → K.majOf y = !cy ∧ y ∈ K.S_1A := by
    intro u y j js cz cy majz hu rfl hus hjsj hpair_z hsps hy_ctrl hy1A
    have hya1 : 1 ≤ (K.coordOf y).val := (K.i1a_spec hy1A).1
    have hmy : K.majOf y = !cy := by
      by_contra hne; have heq : K.majOf y = cy := bool_eq_of_ne_not_p8 hne
      by_cases hmz : majz = cz
      · exact single_coord_cannot_force_output_p8 K.Cmat K.hCmat j (K.coordOf y) hya1 (K.cInOf y) (K.majOutOf j)
          fun x hx hxy => hpair_z x hx ((hy_ctrl _ ((K.i1a_ctrl_in hy1A _ hxy).trans heq)).trans hmz)
      · exact out_coord_cannot_force_output_p8 K.Cmat K.hCmat j js (Ne.symm hjsj) (K.coordOf y) hya1 (!(K.majOutOf js)) (K.cInOf y) (!(K.majOutOf j))
          fun x hx hms hxy => hsps x hx hms ((hy_ctrl _ ((K.i1a_ctrl_in hy1A _ hxy).trans heq)).trans (bool_eq_not_of_ne_p8 hmz))
    refine ⟨hmy, Finset.mem_sdiff.mpr ⟨hy1A, fun hR => ?_⟩⟩
    obtain ⟨_, uM, jM, majM, huM, rfl, hM⟩ := K.lmm_rmm_ctrl (Finset.mem_union_right _ hR)
    have hne_M : ∀ w ∈ K.A_NN, w ≠ K.gOut jM := fun w hw heq => by
      subst heq; exact (Finset.mem_filter.mp hw).2.1 (Finset.mem_filter.mp huM).2.1
    have hjjM : j ≠ jM := fun h => hne_M (K.gOut j) (Finset.mem_sdiff.mp (Finset.mem_filter.mp hu).1).1 (congrArg K.gOut h)
    have hjsM : js ≠ jM := fun h => hne_M (K.gOut js) hus (congrArg K.gOut h)
    have hcm : (!(K.majOf y)) = cy := by rw [hmy, Bool.not_not]
    by_cases hmz : majz = cz
    · exact out_coord_cannot_force_output_p8 K.Cmat K.hCmat j jM hjjM (K.coordOf y) hya1 majM (!(K.cInOf y)) (K.majOutOf j)
        fun x hx hmM hxy => hpair_z x hx ((hy_ctrl _ (((hM x hx).2 hxy hmM).trans hcm)).trans hmz)
    · exact two_out_coord_cannot_force_output_p8 K.Cmat K.hCmat j js jM (Ne.symm hjsj) hjjM hjsM (K.coordOf y) hya1 (!(K.majOutOf js)) majM (!(K.cInOf y)) (!(K.majOutOf j))
        fun x hx hms hmM hxy => hsps x hx hms ((hy_ctrl _ (((hM x hx).2 hxy hmM).trans hcm)).trans (bool_eq_not_of_ne_p8 hmz))
  -- Helper: avoid self for child y ∈ PZR of z = leafNN u (y < leafNN u, so if u reads y then y = hubNN u ∈ H!):
  have havoid_self : ∀ {u y : Fin s}, u ∈ K.A_NN_hi_0A → (K.leftChild (K.leafNN u) = y ∨ K.rightChild (K.leafNN u) = y) →
      (K.leftChild u = y ∨ K.rightChild u = y → y ∈ K.H) := by
    intro u y hu hch hread
    rcases Finset.mem_filter.mp hu with ⟨huhi, hz0A⟩
    obtain ⟨_, _, _, hyL_lt, hyR_lt, _⟩ := K.i0a_spec hz0A
    have hy_lt_z : y.val < (K.leafNN u).val := by rcases hch with h | h <;> [exact h ▸ hyL_lt; exact h ▸ hyR_lt]
    rcases K.ann_star.2.2 u huhi with ⟨hLH, _, _, _⟩ | ⟨hRH, _, hLnH, _⟩
    · rcases hread with h | h
      · exact h ▸ hLH
      · have hz : K.leafNN u = K.rightChild u := by dsimp only [leafNN]; split_ifs; rfl
        rw [hz, h] at hy_lt_z; exact absurd hy_lt_z (lt_irrefl _)
    · rcases hread with h | h
      · have hz : K.leafNN u = K.leftChild u := by dsimp only [leafNN]; split_ifs; rfl
        rw [hz, h] at hy_lt_z; exact absurd hy_lt_z (lt_irrefl _)
      · exact h ▸ hRH
  -- 3. Split A_noO into L_1A1A (neither child in U) and L_e0 (exactly one child in U):
  let L_1A1A := A_noO.filter fun u => K.leftChild (K.leafNN u) ∉ K.U ∧ K.rightChild (K.leafNN u) ∉ K.U
  let L_e0 := A_noO \ L_1A1A
  have hpart_all : A_rem.card ≤ L_O.card + L_1A1A.card + L_e0.card := by
    have h1 : A_noO.card + L_O.card = A_rem.card := Finset.card_sdiff_add_card_eq_card (Finset.filter_subset _ _)
    have h2 : L_e0.card + L_1A1A.card = A_noO.card := Finset.card_sdiff_add_card_eq_card (Finset.filter_subset _ _)
    omega
  -- 3a. L_1A1A.card ≤ K.P_opp.card + K.H.card:
  have hL1A1A_card : L_1A1A.card ≤ K.P_opp.card + K.H.card := by
    have hmem_opp : ∀ u ∈ L_1A1A, minMaxPairP8 (K.leftChild (K.leafNN u)) (K.rightChild (K.leafNN u)) ∈ K.P_opp := by
      intro u hu; rcases Finset.mem_filter.mp hu with ⟨huNo, hLnU, hRnU⟩
      have hu0A := (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp huNo).1).1
      rcases Finset.mem_filter.mp hu0A with ⟨huhi, hz0A⟩
      obtain ⟨j, ch, cz, rfl, hpair, hsib, ⟨us, hus, hus_ne, hus_rd⟩⟩ := K.ann_hi_canon huhi
      obtain ⟨js, rfl, hjsj, hsps⟩ := hsib us hus hus_ne hus_rd
      obtain ⟨hL_eq, hR_eq, hneLR, _, _, cL, cR, majz, hzsp⟩ := K.i0a_spec hz0A
      set z := K.leafNN (K.gOut j); set yL := K.leftChild z; set yR := K.rightChild z
      have hLm := hchild_mem (K.gOut j) huNo yL (Or.inl rfl)
      have hRm := hchild_mem (K.gOut j) huNo yR (Or.inr rfl)
      have hPZR_I1A : ∀ (y w : Fin s) (cy cw : Bool),
          (K.leftChild z = y ∨ K.rightChild z = y) →
          (∀ xb, K.P.trace xb (.gate z) = !majz ↔ (K.P.trace xb (.gate y) = !cy ∧ K.P.trace xb (.gate w) = !cw)) →
          y ∈ K.Z_MN ∪ K.P_NN → w ∈ K.I_1A → False := by
        intro y w cy cw hy_ch hsp_yw hyZP hw1A
        obtain ⟨j', cy', _, hne', _, hsp'⟩ := K.pzr_ctrl_canon hyZP (K.gOut j) (havoid_self hu0A hy_ch)
        have hjj' : j ≠ j' := fun h => hne' (congrArg K.gOut h.symm)
        have hcy_eq := hpzr_eq hu0A rfl hjj' hjsj (fun x hx => (hpair x hx).2.2) (fun x hx => (hsps x hx).2.1)
          (i0_ctrl_p8 hsp_yw).1 (fun x hx => (hsp' x hx).2)
        have hmw' := (hi1a_ok hu0A rfl hus hjsj (fun x hx => (hpair x hx).2.2) (fun x hx => (hsps x hx).2.1) (i0_ctrl_p8 hsp_yw).2 hw1A).1
        have hwa1 := (K.i1a_spec hw1A).1
        by_cases hmz : majz = cz
        · by_cases hjs' : js = j'
          · subst hjs'
            exact out_coord_cannot_force_output_p8 K.Cmat K.hCmat j js (Ne.symm hjsj) (K.coordOf w) hwa1 (!(K.majOutOf js)) (K.cInOf w) (!(K.majOutOf j))
              fun x hx hms hxw => (hsps x hx).2.1 hms (by rw [← hmz]; exact (hsp_yw _).mpr ⟨hcy_eq ▸ (hsp' x hx).2 hms, (K.i1a_ctrl_in hw1A _ hxw).trans hmw'⟩)
          · exact two_out_coord_cannot_force_output_p8 K.Cmat K.hCmat j js j' (Ne.symm hjsj) hjj' hjs' (K.coordOf w) hwa1 (!(K.majOutOf js)) (!(K.majOutOf j')) (K.cInOf w) (!(K.majOutOf j))
              fun x hx hms hm' hxw => (hsps x hx).2.1 hms (by rw [← hmz]; exact (hsp_yw _).mpr ⟨hcy_eq ▸ (hsp' x hx).2 hm', (K.i1a_ctrl_in hw1A _ hxw).trans hmw'⟩)
        · have hmz' : majz = !cz := bool_eq_not_of_ne_p8 hmz
          exact out_coord_cannot_force_output_p8 K.Cmat K.hCmat j j' hjj' (K.coordOf w) hwa1 (!(K.majOutOf j')) (K.cInOf w) (K.majOutOf j)
            fun x hx hm' hxw => (hpair x hx).2.2 (by have h := (hsp_yw _).mpr ⟨hcy_eq ▸ (hsp' x hx).2 hm', (K.i1a_ctrl_in hw1A _ hxw).trans hmw'⟩; rw [hmz', Bool.not_not] at h; exact h)
      rcases hLm with hLZP | hL1A | hLU
      · rcases hRm with hRZP | hR1A | hRU
        · exfalso -- (PZR, PZR):
          obtain ⟨j₁, cL', hu₁A, hne₁, hread₁, hsp₁⟩ := K.pzr_ctrl_canon hLZP (K.gOut j) (havoid_self hu0A (Or.inl rfl))
          obtain ⟨j₂, cR', hu₂A, hne₂, hread₂, hsp₂⟩ := K.pzr_ctrl_canon hRZP (K.gOut j) (havoid_self hu0A (Or.inr rfl))
          have hjj₁ : j ≠ j₁ := fun h => hne₁ (congrArg K.gOut h.symm)
          have hjj₂ : j ≠ j₂ := fun h => hne₂ (congrArg K.gOut h.symm)
          have hcL_eq := hpzr_eq hu0A rfl hjj₁ hjsj (fun x hx => (hpair x hx).2.2) (fun x hx => (hsps x hx).2.1) (i0_ctrl_p8 hzsp).1 (fun x hx => (hsp₁ x hx).2)
          have hcR_eq := hpzr_eq hu0A rfl hjj₂ hjsj (fun x hx => (hpair x hx).2.2) (fun x hx => (hsps x hx).2.1) (i0_ctrl_p8 hzsp).2 (fun x hx => (hsp₂ x hx).2)
          by_cases h12 : j₁ = j₂
          · subst h12
            obtain ⟨k, hlo, hhi, hkj, hkj₁⟩ := all4_output_pair_p8 j j₁ hjj₁
              (if majz = cz then K.majOutOf j else !(K.majOutOf j)) (!(K.majOutOf j₁))
            -- Wait: if majz = !cz then j₁ = !majOutOf j₁ gives yL = !cL ∧ yR = !cR ⇒ z = cz ⇒ k_j = majOutOf j!
            -- What if majz = cz? Then j₁ = !majOutOf j₁ gives z = !cz, AND if j₁ = js then h = !ch too (all4!), else j₁ ≠ js so all8 on (j, js, j₁)!
            by_cases hmz : majz = cz
            · by_cases hjs₁ : js = j₁
              · subst hjs₁
                obtain ⟨k', hlo', hhi', hkj', hkjs'⟩ := all4_output_pair_p8 j js (Ne.symm hjsj) (K.majOutOf j) (!(K.majOutOf js))
                have hne0 := zmod_ne_zero_of_unique_range_p8 hlo' hhi'
                have hms : K.Cmat.eval (encodeSecpPoint ((k' : ZMod Secp256k1.n) • Secp256k1.gen)) js = !(K.majOutOf js) := by
                  rw [exact_b2_eval_at_unique_p8 K.Cmat K.hCmat hlo' hhi' js, hkjs']
                have hf := (hsps _ hne0).2.1 hms (by rw [← hmz]; exact (hzsp _).mpr ⟨hcL_eq ▸ (hsp₁ _ hne0).2 hms, hcR_eq ▸ (hsp₂ _ hne0).2 hms⟩)
                rw [exact_b2_eval_at_unique_p8 K.Cmat K.hCmat hlo' hhi' j, hkj'] at hf; cases hm0 : K.majOutOf j <;> rw [hm0] at hf <;> cases hf
              · obtain ⟨k', hlo', hhi', hkj', hkjs', hkj1'⟩ := all8_output_triple_p8 j js j₁ (Ne.symm hjsj) hjj₁ hjs₁ (K.majOutOf j) (!(K.majOutOf js)) (!(K.majOutOf j₁))
                have hne0 := zmod_ne_zero_of_unique_range_p8 hlo' hhi'
                have hm1 : K.Cmat.eval (encodeSecpPoint ((k' : ZMod Secp256k1.n) • Secp256k1.gen)) j₁ = !(K.majOutOf j₁) := by
                  rw [exact_b2_eval_at_unique_p8 K.Cmat K.hCmat hlo' hhi' j₁, hkj1']
                have hf := (hsps _ hne0).2.1 (by rw [exact_b2_eval_at_unique_p8 K.Cmat K.hCmat hlo' hhi' js, hkjs'])
                  (by rw [← hmz]; exact (hzsp _).mpr ⟨hcL_eq ▸ (hsp₁ _ hne0).2 hm1, hcR_eq ▸ (hsp₂ _ hne0).2 hm1⟩)
                rw [exact_b2_eval_at_unique_p8 K.Cmat K.hCmat hlo' hhi' j, hkj'] at hf; cases hm0 : K.majOutOf j <;> rw [hm0] at hf <;> cases hf
            · have hmz' : majz = !cz := bool_eq_not_of_ne_p8 hmz
              simp only [hmz, ↓reduceIte] at hkj
              have hne0 := zmod_ne_zero_of_unique_range_p8 hlo hhi
              have hm1 : K.Cmat.eval (encodeSecpPoint ((k : ZMod Secp256k1.n) • Secp256k1.gen)) j₁ = !(K.majOutOf j₁) := by
                rw [exact_b2_eval_at_unique_p8 K.Cmat K.hCmat hlo hhi j₁, hkj₁]
              have hf := (hpair _ hne0).2.2 (by have h := (hzsp _).mpr ⟨hcL_eq ▸ (hsp₁ _ hne0).2 hm1, hcR_eq ▸ (hsp₂ _ hne0).2 hm1⟩; rw [hmz', Bool.not_not] at h; exact h)
              rw [exact_b2_eval_at_unique_p8 K.Cmat K.hCmat hlo hhi j, hkj] at hf; cases hm0 : K.majOutOf j <;> rw [hm0] at hf <;> cases hf
          · let J : Finset (Fin 256) := {j, js, j₁, j₂}
            let f : Fin 256 → Bool := fun i => if i = j then (if majz = cz then K.majOutOf j else !(K.majOutOf j)) else !(K.majOutOf i)
            exact all_k_outputs_forbid_p8 K.Cmat K.hCmat J (card_insert4_le_10_p8 j js j₁ j₂) f fun x hx hf => by
              have hfj : K.Cmat.eval (encodeSecpPoint (x • Secp256k1.gen)) j = if majz = cz then K.majOutOf j else !(K.majOutOf j) := by
                simpa [f] using hf j (by simp [J])
              have hfjs : K.Cmat.eval (encodeSecpPoint (x • Secp256k1.gen)) js = !(K.majOutOf js) := by
                simpa [f, hjsj] using hf js (by simp [J])
              have hfj1 : K.Cmat.eval (encodeSecpPoint (x • Secp256k1.gen)) j₁ = !(K.majOutOf j₁) := by
                simpa [f, Ne.symm hjj₁] using hf j₁ (by simp [J])
              have hfj2 : K.Cmat.eval (encodeSecpPoint (x • Secp256k1.gen)) j₂ = !(K.majOutOf j₂) := by
                simpa [f, Ne.symm hjj₂] using hf j₂ (by simp [J])
              by_cases hmz : majz = cz
              · simp only [hmz, ↓reduceIte] at hfj
                have hbad := (hsps x hx).2.1 hfjs (by rw [← hmz]; exact (hzsp _).mpr ⟨hcL_eq ▸ (hsp₁ x hx).2 hfj1, hcR_eq ▸ (hsp₂ x hx).2 hfj2⟩)
                rw [hfj] at hbad; cases hm0 : K.majOutOf j <;> rw [hm0] at hbad <;> cases hbad
              · have hmz' : majz = !cz := bool_eq_not_of_ne_p8 hmz
                simp only [hmz, ↓reduceIte] at hfj
                have hbad := (hpair x hx).2.2 (by have h := (hzsp _).mpr ⟨hcL_eq ▸ (hsp₁ x hx).2 hfj1, hcR_eq ▸ (hsp₂ x hx).2 hfj2⟩; rw [hmz', Bool.not_not] at h; exact h)
                rw [hfj] at hbad; cases hm0 : K.majOutOf j <;> rw [hm0] at hbad <;> cases hbad
        · exfalso; exact hPZR_I1A yL yR cL cR (Or.inl rfl) hzsp hLZP hR1A
        · exact absurd hRU hRnU
      · rcases hRm with hRZP | hR1A | hRU
        · exfalso; exact hPZR_I1A yR yL cR cL (Or.inr rfl) (fun xb => (hzsp xb).trans and_comm) hRZP hL1A
        · -- Both yL, yR ∈ I_1A!
          obtain ⟨hmL, hLS⟩ := hi1a_ok hu0A rfl hus hjsj (fun x hx => (hpair x hx).2.2) (fun x hx => (hsps x hx).2.1) (i0_ctrl_p8 hzsp).1 hL1A
          obtain ⟨hmR, hRS⟩ := hi1a_ok hu0A rfl hus hjsj (fun x hx => (hpair x hx).2.2) (fun x hx => (hsps x hx).2.1) (i0_ctrl_p8 hzsp).2 hR1A
          have hLa1 := (K.i1a_spec hL1A).1; have hRa1 := (K.i1a_spec hR1A).1
          have hopp_LR : K.coordOf yL = K.coordOf yR ∧ K.cInOf yL ≠ K.cInOf yR := by
            by_cases hceq : K.coordOf yL = K.coordOf yR
            · refine ⟨hceq, fun hpeq => ?_⟩
              by_cases hmz : majz = cz
              · exact out_coord_cannot_force_output_p8 K.Cmat K.hCmat j js (Ne.symm hjsj) (K.coordOf yL) hLa1 (!(K.majOutOf js)) (K.cInOf yL) (!(K.majOutOf j))
                  fun x hx hms hxL => (hsps x hx).2.1 hms (by rw [← hmz]; exact (hzsp _).mpr ⟨(K.i1a_ctrl_in hL1A _ hxL).trans hmL, (K.i1a_ctrl_in hR1A _ (by rw [← hceq, ← hpeq]; exact hxL)).trans hmR⟩)
              · exact single_coord_cannot_force_output_p8 K.Cmat K.hCmat j (K.coordOf yL) hLa1 (K.cInOf yL) (K.majOutOf j)
                  fun x hx hxL => (hpair x hx).2.2 (by have h := (hzsp _).mpr ⟨(K.i1a_ctrl_in hL1A _ hxL).trans hmL, (K.i1a_ctrl_in hR1A _ (by rw [← hceq, ← hpeq]; exact hxL)).trans hmR⟩; rw [bool_eq_not_of_ne_p8 hmz, Bool.not_not] at h; exact h)
            · exfalso
              by_cases hmz : majz = cz
              · exact out_pair_coord_cannot_force_output_p8 K.Cmat K.hCmat j js (Ne.symm hjsj) (K.coordOf yL) (K.coordOf yR) hLa1 hRa1 hceq (!(K.majOutOf js)) (K.cInOf yL) (K.cInOf yR) (!(K.majOutOf j))
                  fun x hx hms hxL hxR => (hsps x hx).2.1 hms (by rw [← hmz]; exact (hzsp _).mpr ⟨(K.i1a_ctrl_in hL1A _ hxL).trans hmL, (K.i1a_ctrl_in hR1A _ hxR).trans hmR⟩)
              · exact pair_coord_cannot_force_output_p8 K.Cmat K.hCmat j (K.coordOf yL) (K.coordOf yR) hLa1 hRa1 hceq (K.cInOf yL) (K.cInOf yR) (K.majOutOf j)
                  fun x hx hxL hxR => (hpair x hx).2.2 (by have h := (hzsp _).mpr ⟨(K.i1a_ctrl_in hL1A _ hxL).trans hmL, (K.i1a_ctrl_in hR1A _ hxR).trans hmR⟩; rw [bool_eq_not_of_ne_p8 hmz, Bool.not_not] at h; exact h)
          have hpm := minMaxPairP8_mem hLS hRS hneLR
          rcases Finset.mem_filter.mp hpm with ⟨hprod, hlt⟩
          refine Finset.mem_filter.mpr ⟨hprod, hlt, ?_, ?_⟩
          · dsimp only [minMaxPairP8]; split_ifs <;> [exact hopp_LR.1; exact hopp_LR.1.symm]
          · dsimp only [minMaxPairP8]; split_ifs <;> [exact hopp_LR.2; exact Ne.symm hopp_LR.2]
        · exact absurd hRU hRnU
      · exact absurd hLU hLnU
    exact (K.ann_0a_pair_card_le L_1A1A K.P_opp (fun u hu => (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp (Finset.mem_filter.mp hu).1).1).1) hmem_opp).1
  -- 3b. L_e0.card ≤ 2 * K.U.card:
  have hLe0_card : L_e0.card ≤ 2 * K.U.card := by
    have hLe0_spec : ∀ u ∈ L_e0,
        u ∈ A_noO ∧ u ∈ K.A_NN_hi_0A ∧ K.eUOf (K.leafNN u) ∈ K.U ∧ K.yUOf (K.leafNN u) ∉ K.U ∧
        (K.leftChild (K.leafNN u) = K.yUOf (K.leafNN u) ∨ K.rightChild (K.leafNN u) = K.yUOf (K.leafNN u)) ∧
        (K.yUOf (K.leafNN u) ∈ (K.Z_MN ∪ K.P_NN) ∨ K.yUOf (K.leafNN u) ∈ K.I_1A) := by
      intro u hu; rcases Finset.mem_sdiff.mp hu with ⟨huNo, hun1A⟩
      have huR := (Finset.mem_sdiff.mp huNo).1
      have hu0A := (Finset.mem_sdiff.mp huR).1; have hnL00 := (Finset.mem_sdiff.mp huR).2
      have hnot_both_nU : ¬ (K.leftChild (K.leafNN u) ∉ K.U ∧ K.rightChild (K.leafNN u) ∉ K.U) :=
        fun h => hun1A (Finset.mem_filter.mpr ⟨huNo, h⟩)
      by_cases hLU : K.leftChild (K.leafNN u) ∈ K.U
      · have hRnU : K.rightChild (K.leafNN u) ∉ K.U := fun hRU => hnL00 (Finset.mem_filter.mpr ⟨hu0A, hLU, hRU⟩)
        have hm := hchild_mem u huNo (K.rightChild (K.leafNN u)) (Or.inr rfl)
        refine ⟨huNo, hu0A, by simp [eUOf, hLU], by simp [yUOf, hLU, hRnU], Or.inr (by simp [yUOf, hLU]), ?_⟩
        simp only [yUOf, hLU, ↓reduceIte]
        rcases hm with h1 | h2 | h3 <;> [exact Or.inl h1; exact Or.inr h2; exact absurd h3 hRnU]
      · have hRU : K.rightChild (K.leafNN u) ∈ K.U := by by_contra hRnU; exact hnot_both_nU ⟨hLU, hRnU⟩
        have hm := hchild_mem u huNo (K.leftChild (K.leafNN u)) (Or.inl rfl)
        refine ⟨huNo, hu0A, by simp [eUOf, hLU, hRU], by simp [yUOf, hLU], Or.inl (by simp [yUOf, hLU]), ?_⟩
        simp only [yUOf, hLU, ↓reduceIte]
        rcases hm with h1 | h2 | h3 <;> [exact Or.inl h1; exact Or.inr h2; exact absurd h3 hLU]
    -- Helper: extract canonical (j, ch, cz, cy, majz, e, ce) for u ∈ L_e0:
    have hLe0_canon : ∀ u ∈ L_e0,
        ∃ (j : Fin 256) (ch cz cy majz : Bool), u = K.gOut j ∧
          (∀ xb : Fin 513 → Bool, K.P.trace xb (.gate (K.leafNN u)) = !majz ↔
            (K.P.trace xb (.gate (K.eUOf (K.leafNN u))) = !(K.ceUOf (K.leafNN u)) ∧
             K.P.trace xb (.gate (K.yUOf (K.leafNN u))) = !cy)) ∧
          (∀ x : ZMod Secp256k1.n, x ≠ 0 →
            (K.Cmat.eval (encodeSecpPoint (x • Secp256k1.gen)) j = !(K.majOutOf j) ↔
              (K.P.trace (encodeSecpPoint (x • Secp256k1.gen)) (.gate (K.hubNN u)) = !ch ∧
               K.P.trace (encodeSecpPoint (x • Secp256k1.gen)) (.gate (K.leafNN u)) = !cz)) ∧
            (K.P.trace (encodeSecpPoint (x • Secp256k1.gen)) (.gate (K.hubNN u)) = ch →
              K.Cmat.eval (encodeSecpPoint (x • Secp256k1.gen)) j = K.majOutOf j) ∧
            (K.P.trace (encodeSecpPoint (x • Secp256k1.gen)) (.gate (K.leafNN u)) = cz →
              K.Cmat.eval (encodeSecpPoint (x • Secp256k1.gen)) j = K.majOutOf j)) ∧
          (∀ u_s ∈ K.A_NN, u_s ≠ u → (K.leftChild u_s = K.hubNN u ∨ K.rightChild u_s = K.hubNN u) →
            ∃ js : Fin 256, u_s = K.gOut js ∧ js ≠ j ∧
              ∀ x : ZMod Secp256k1.n, x ≠ 0 →
                (K.Cmat.eval (encodeSecpPoint (x • Secp256k1.gen)) js = !(K.majOutOf js) →
                  K.P.trace (encodeSecpPoint (x • Secp256k1.gen)) (.gate (K.hubNN u)) = !ch) ∧
                (K.Cmat.eval (encodeSecpPoint (x • Secp256k1.gen)) js = !(K.majOutOf js) →
                  K.P.trace (encodeSecpPoint (x • Secp256k1.gen)) (.gate (K.leafNN u)) = !cz →
                  K.Cmat.eval (encodeSecpPoint (x • Secp256k1.gen)) j = !(K.majOutOf j)) ∧
                (K.Cmat.eval (encodeSecpPoint (x • Secp256k1.gen)) js = !(K.majOutOf js) →
                  K.Cmat.eval (encodeSecpPoint (x • Secp256k1.gen)) j = K.majOutOf j →
                  K.P.trace (encodeSecpPoint (x • Secp256k1.gen)) (.gate (K.leafNN u)) = cz)) ∧
          (∃ u_s ∈ K.A_NN, u_s ≠ u ∧ (K.leftChild u_s = K.hubNN u ∨ K.rightChild u_s = K.hubNN u)) := by
      intro u hu; have hu0A := (hLe0_spec u hu).2.1
      rcases Finset.mem_filter.mp hu0A with ⟨huhi, hz0A⟩
      obtain ⟨j, ch, cz, rfl, hpair, hsib, hex⟩ := K.ann_hi_canon huhi
      obtain ⟨_, _, _, _, _, hzsp⟩ := K.i0a_spec_canon hz0A
      set t := andTypeTripleP8 (K.P.lines (K.leafNN (K.gOut j))).op
      by_cases hLU : K.leftChild (K.leafNN (K.gOut j)) ∈ K.U
      · refine ⟨j, ch, cz, t.2.1, t.2.2, rfl, fun xb => ?_, hpair, hsib, hex⟩
        simp only [eUOf, yUOf, ceUOf, hLU, ↓reduceIte]; exact hzsp xb
      · refine ⟨j, ch, cz, t.1, t.2.2, rfl, fun xb => ?_, hpair, hsib, hex⟩
        simp only [eUOf, yUOf, ceUOf, hLU, ↓reduceIte]; exact (hzsp xb).trans and_comm
    -- Claim 1: Two distinct gates u₁, u₂ ∈ L_e0 sharing e = eUOf (leafNN u) CANNOT have different hubs!
    have hsame_hub : ∀ u₁ ∈ L_e0, ∀ u₂ ∈ L_e0, K.eUOf (K.leafNN u₁) = K.eUOf (K.leafNN u₂) → K.hubNN u₁ = K.hubNN u₂ := by
      have hdiff_lt : ∀ u₁ ∈ L_e0, ∀ u₂ ∈ L_e0, K.eUOf (K.leafNN u₁) = K.eUOf (K.leafNN u₂) →
          K.hubNN u₁ ≠ K.hubNN u₂ → (K.leafNN u₁).val < (K.leafNN u₂).val → False := by
        intro u₁ h1 u₂ h2 he_eq hhub_ne hlt12
        obtain ⟨_, hu₁0A, _, _, hy₁ch, hy₁m⟩ := hLe0_spec u₁ h1
        obtain ⟨_, hu₂0A, _, _, hy₂ch, hy₂m⟩ := hLe0_spec u₂ h2
        obtain ⟨j₁, ch₁, cz₁, cy₁, majz₁, rfl, hsp₁, hp₁, hsib₁, ⟨us₁, hus₁, hus₁_ne, hus₁_rd⟩⟩ := hLe0_canon u₁ h1
        obtain ⟨j₂, ch₂, cz₂, cy₂, majz₂, rfl, hsp₂, hp₂, hsib₂, ⟨us₂, hus₂, hus₂_ne, hus₂_rd⟩⟩ := hLe0_canon u₂ h2
        obtain ⟨js₁, rfl, hjs1_1, hsp_s1⟩ := hsib₁ us₁ hus₁ hus₁_ne hus₁_rd
        obtain ⟨js₂, rfl, hjs2_2, hsp_s2⟩ := hsib₂ us₂ hus₂ hus₂_ne hus₂_rd
        have hu₁hi := (Finset.mem_filter.mp hu₁0A).1; have hu₂hi := (Finset.mem_filter.mp hu₂0A).1
        have hh₁H := (K.ann_hi_spec hu₁hi).1; have hh₂H := (K.ann_hi_spec hu₂hi).1
        have h12_ne : j₁ ≠ j₂ := fun h => hhub_ne (by rw [h])
        have hjs1_2 : js₁ ≠ j₂ := fun h => hhub_ne (K.ann_hi_hub_unique hu₂hi hh₁H (by rw [← h]; exact hus₁_rd)).symm
        have hjs2_1 : js₂ ≠ j₁ := fun h => hhub_ne (K.ann_hi_hub_unique hu₁hi hh₂H (by rw [← h]; exact hus₂_rd))
        have hjs12 : js₁ ≠ js₂ := by
          intro h
          have h1hi : K.gOut js₁ ∈ K.A_NN_hi := Finset.mem_sdiff.mpr ⟨hus₁, fun hI => by
            have hd := (Finset.mem_filter.mp hI).2; have h2d := (Finset.mem_filter.mp hh₁H).2
            rcases hus₁_rd with hr | hr <;> [rw [hr] at hd; rw [hr] at hd] <;> omega⟩
          exact hhub_ne ((K.ann_hi_hub_unique h1hi hh₁H hus₁_rd).symm.trans (K.ann_hi_hub_unique h1hi hh₂H (h ▸ hus₂_rd)))
        set e := K.eUOf (K.leafNN (K.gOut j₁)); set ce₁ := K.ceUOf (K.leafNN (K.gOut j₁)); set ce₂ := K.ceUOf (K.leafNN (K.gOut j₂))
        have hsp₂' : ∀ xb, K.P.trace xb (.gate (K.leafNN (K.gOut j₂))) = !majz₂ ↔ (K.P.trace xb (.gate e) = !ce₂ ∧ K.P.trace xb (.gate (K.yUOf (K.leafNN (K.gOut j₂)))) = !cy₂) :=
          fun xb => by rw [he_eq]; exact hsp₂ xb
        by_cases hce : ce₁ = ce₂
        · -- Same ce:
          by_cases hP1_N2 : majz₁ = cz₁ ∧ majz₂ = !cz₂
          · -- u₁ is Type P (j₁ = !maj₁ -> e = !ce), u₂ is Type N ((y₂ = !cy₂ ∧ e = !ce) -> k_{j₂} = maj₂):
            have hf1 : ∀ x : ZMod Secp256k1.n, x ≠ 0 → K.Cmat.eval (encodeSecpPoint (x • Secp256k1.gen)) j₁ = !(K.majOutOf j₁) →
                K.P.trace (encodeSecpPoint (x • Secp256k1.gen)) (.gate e) = !ce₂ := fun x hx hm => by
              rw [← hce]; exact ((hsp₁ _).mp (hP1_N2.1.symm ▸ ((hp₁ x hx).1.mp hm).2)).1
            rcases hy₂m with hy2ZP | hy2_1A
            · obtain ⟨j', cy', _, hne', _, hsp'⟩ := K.pzr_ctrl_canon hy2ZP (K.gOut j₂) (havoid_self hu₂0A hy₂ch)
              have hj2' : j₂ ≠ j' := fun h => hne' (congrArg K.gOut h.symm)
              have hcy2_eq := hpzr_eq hu₂0A rfl hj2' hjs2_2 (fun x hx => (hp₂ x hx).2.2) (fun x hx => (hsp_s2 x hx).2.1) (i0_ctrl_p8 hsp₂').2 (fun x hx => (hsp' x hx).2)
              let J : Finset (Fin 256) := {j₂, j₁, j'}
              let f : Fin 256 → Bool := fun i => if i = j₂ then !(K.majOutOf j₂) else !(K.majOutOf i)
              exact all_k_outputs_forbid_p8 K.Cmat K.hCmat J (card_insert3_le_10_p8 j₂ j₁ j') f fun x hx hf => by
                have hf2 : K.Cmat.eval (encodeSecpPoint (x • Secp256k1.gen)) j₂ = !(K.majOutOf j₂) := by simpa [f] using hf j₂ (by simp [J])
                have hf1v : K.Cmat.eval (encodeSecpPoint (x • Secp256k1.gen)) j₁ = !(K.majOutOf j₁) := by simpa [f, h12_ne] using hf j₁ (by simp [J])
                have hf'v : K.Cmat.eval (encodeSecpPoint (x • Secp256k1.gen)) j' = !(K.majOutOf j') := by simpa [f, Ne.symm hj2'] using hf j' (by simp [J])
                have hbad := (hp₂ x hx).2.2 (by have h := (hsp₂' _).mpr ⟨hf1 x hx hf1v, hcy2_eq ▸ (hsp' x hx).2 hf'v⟩; rw [hP1_N2.2, Bool.not_not] at h; exact h)
                rw [hf2] at hbad; cases hm0 : K.majOutOf j₂ <;> rw [hm0] at hbad <;> cases hbad
            · have hmy2 := (hi1a_ok hu₂0A rfl hus₂ hjs2_2 (fun x hx => (hp₂ x hx).2.2) (fun x hx => (hsp_s2 x hx).2.1) (i0_ctrl_p8 hsp₂').2 hy2_1A).1
              exact out_coord_cannot_force_output_p8 K.Cmat K.hCmat j₂ j₁ (Ne.symm h12_ne) (K.coordOf (K.yUOf (K.leafNN (K.gOut j₂)))) (K.i1a_spec hy2_1A).1
                (!(K.majOutOf j₁)) (K.cInOf (K.yUOf (K.leafNN (K.gOut j₂)))) (K.majOutOf j₂) fun x hx hm1 hxy =>
                (hp₂ x hx).2.2 (by have h := (hsp₂' _).mpr ⟨hf1 x hx hm1, (K.i1a_ctrl_in hy2_1A _ hxy).trans hmy2⟩; rw [hP1_N2.2, Bool.not_not] at h; exact h)
          · -- Otherwise either u₂ is Type P, or both u₁, u₂ are Type N! Use u₂ to force e = !ce₁ and kill u₁!
            have hcase : majz₂ = cz₂ ∨ (majz₁ = !cz₁ ∧ majz₂ = !cz₂) := by
              by_cases h2P : majz₂ = cz₂
              · exact Or.inl h2P
              · exact Or.inr ⟨by by_contra h1N; exact hP1_N2 ⟨bool_eq_of_ne_not_p8 h1N, bool_eq_not_of_ne_p8 h2P⟩, bool_eq_not_of_ne_p8 h2P⟩
            have hf2_e : ∀ x : ZMod Secp256k1.n, x ≠ 0 →
                K.Cmat.eval (encodeSecpPoint (x • Secp256k1.gen)) j₂ = (if majz₂ = cz₂ then !(K.majOutOf j₂) else K.majOutOf j₂) →
                K.Cmat.eval (encodeSecpPoint (x • Secp256k1.gen)) js₂ = !(K.majOutOf js₂) →
                K.P.trace (encodeSecpPoint (x • Secp256k1.gen)) (.gate e) = !ce₁ := fun x hx hm2 hms2 => by
              rw [hce]; by_cases h2P : majz₂ = cz₂
              · simp only [h2P, ↓reduceIte] at hm2; exact ((hsp₂' _).mp (h2P.symm ▸ ((hp₂ x hx).1.mp hm2).2)).1
              · simp only [h2P, ↓reduceIte] at hm2
                exact ((hsp₂' _).mp (by rw [bool_eq_not_of_ne_p8 h2P, Bool.not_not]; exact (hsp_s2 x hx).2.2 hms2 hm2)).1
            rcases hy₁m with hy1ZP | hy1_1A
            · -- Pick j' reading y₁ with j' ∉ {j₁, j₂}!
              have hy1_lt_z2 : (K.yUOf (K.leafNN (K.gOut j₁))).val < (K.leafNN (K.gOut j₂)).val := by
                have hsp := K.i0a_spec (Finset.mem_filter.mp hu₁0A).2
                have hlt : (K.yUOf (K.leafNN (K.gOut j₁))).val < (K.leafNN (K.gOut j₁)).val := by
                  dsimp only [yUOf]; split_ifs <;> [exact hsp.2.2.2.2.1; exact hsp.2.2.2.1]
                exact lt_trans hlt hlt12
              have hex_j' : ∃ (j' : Fin 256) (cy' : Bool), j' ≠ j₁ ∧ j' ≠ j₂ ∧
                  ∀ x : ZMod Secp256k1.n, x ≠ 0 → K.Cmat.eval (encodeSecpPoint (x • Secp256k1.gen)) j' = !(K.majOutOf j') →
                    K.P.trace (encodeSecpPoint (x • Secp256k1.gen)) (.gate (K.yUOf (K.leafNN (K.gOut j₁)))) = !cy' := by
                by_cases h_is_h2 : K.yUOf (K.leafNN (K.gOut j₁)) = K.hubNN (K.gOut j₂)
                · exact ⟨js₂, ch₂, hjs2_1, hjs2_2, fun x hx hm => by rw [h_is_h2]; exact (hsp_s2 x hx).1 hm⟩
                · by_cases h_is_h1 : K.yUOf (K.leafNN (K.gOut j₁)) = K.hubNN (K.gOut j₁)
                  · exact ⟨js₁, ch₁, hjs1_1, hjs1_2, fun x hx hm => by rw [h_is_h1]; exact (hsp_s1 x hx).1 hm⟩
                  · obtain ⟨j', cy', _, hne1', hread', hsp'⟩ := K.pzr_ctrl_canon hy1ZP (K.gOut j₁) (havoid_self hu₁0A hy₁ch)
                    have hne2' : K.gOut j' ≠ K.gOut j₂ := by
                      intro heq; rw [heq] at hread'
                      rcases K.ann_star.2.2 (K.gOut j₂) hu₂hi with ⟨hL, _, _, _⟩ | ⟨_, _, hLn, _⟩
                      · rcases hread' with hl | hr
                        · exact h_is_h2 (hl.symm.trans (by dsimp only [hubNN]; split_ifs; rfl))
                        · have hz2 : K.leafNN (K.gOut j₂) = K.rightChild (K.gOut j₂) := by dsimp only [leafNN]; split_ifs; rfl
                          rw [hz2, hr] at hy1_lt_z2; exact lt_irrefl _ hy1_lt_z2
                      · rcases hread' with hl | hr
                        · have hz2 : K.leafNN (K.gOut j₂) = K.leftChild (K.gOut j₂) := by dsimp only [leafNN]; split_ifs; rfl
                          rw [hz2, hl] at hy1_lt_z2; exact lt_irrefl _ hy1_lt_z2
                        · exact h_is_h2 (hr.symm.trans (by dsimp only [hubNN]; split_ifs; rfl))
                    exact ⟨j', cy', fun h => hne1' (congrArg K.gOut h), fun h => hne2' (congrArg K.gOut h), fun x hx => (hsp' x hx).2⟩
              obtain ⟨j', cy', hj'1, hj'2, hsp'⟩ := hex_j'
              have hcy1_eq := hpzr_eq hu₁0A rfl (Ne.symm hj'1) hjs1_1 (fun x hx => (hp₁ x hx).2.2) (fun x hx => (hsp_s1 x hx).2.1) (i0_ctrl_p8 hsp₁).2 hsp'
              let J : Finset (Fin 256) := insert j' {j₁, js₁, j₂, js₂}
              have hJ5 : J.card ≤ 10 := by
                have h1 := Finset.card_insert_le j' ({j₁, js₁, j₂, js₂} : Finset (Fin 256))
                have h2 := Finset.card_insert_le j₁ ({js₁, j₂, js₂} : Finset (Fin 256))
                have h3 := Finset.card_insert_le js₁ ({j₂, js₂} : Finset (Fin 256))
                have h4 := Finset.card_le_two (a := j₂) (b := js₂)
                change (insert j' ({j₁, js₁, j₂, js₂} : Finset (Fin 256))).card ≤ 10; omega
              let f : Fin 256 → Bool := fun i =>
                if i = j₁ then (if majz₁ = cz₁ then K.majOutOf j₁ else !(K.majOutOf j₁))
                else if i = j₂ then (if majz₂ = cz₂ then !(K.majOutOf j₂) else K.majOutOf j₂)
                else !(K.majOutOf i)
              exact all_k_outputs_forbid_p8 K.Cmat K.hCmat J hJ5 f fun x hx hf => by
                have hf1v : K.Cmat.eval (encodeSecpPoint (x • Secp256k1.gen)) j₁ = if majz₁ = cz₁ then K.majOutOf j₁ else !(K.majOutOf j₁) := by
                  simpa [f] using hf j₁ (by simp [J])
                have hfs1v : K.Cmat.eval (encodeSecpPoint (x • Secp256k1.gen)) js₁ = !(K.majOutOf js₁) := by
                  simpa [f, hjs1_1, hjs1_2] using hf js₁ (by simp [J])
                have hf2v : K.Cmat.eval (encodeSecpPoint (x • Secp256k1.gen)) j₂ = if majz₂ = cz₂ then !(K.majOutOf j₂) else K.majOutOf j₂ := by
                  simpa [f, Ne.symm h12_ne] using hf j₂ (by simp [J])
                have hfs2v : K.Cmat.eval (encodeSecpPoint (x • Secp256k1.gen)) js₂ = !(K.majOutOf js₂) := by
                  simpa [f, hjs2_1, hjs2_2] using hf js₂ (by simp [J])
                have hf'v : K.Cmat.eval (encodeSecpPoint (x • Secp256k1.gen)) j' = !(K.majOutOf j') := by
                  simpa [f, hj'1, hj'2] using hf j' (by simp [J])
                have hev := hf2_e x hx hf2v hfs2v
                have hyv := hcy1_eq ▸ hsp' x hx hf'v
                by_cases h1P : majz₁ = cz₁
                · simp only [h1P, ↓reduceIte] at hf1v
                  have hbad := (hsp_s1 x hx).2.1 hfs1v (by rw [← h1P]; exact (hsp₁ _).mpr ⟨hev, hyv⟩)
                  rw [hf1v] at hbad; cases hm0 : K.majOutOf j₁ <;> rw [hm0] at hbad <;> cases hbad
                · simp only [h1P, ↓reduceIte] at hf1v
                  have hbad := (hp₁ x hx).2.2 (by have h := (hsp₁ _).mpr ⟨hev, hyv⟩; rw [bool_eq_not_of_ne_p8 h1P, Bool.not_not] at h; exact h)
                  rw [hf1v] at hbad; cases hm0 : K.majOutOf j₁ <;> rw [hm0] at hbad <;> cases hbad
            · have hmy1 := (hi1a_ok hu₁0A rfl hus₁ hjs1_1 (fun x hx => (hp₁ x hx).2.2) (fun x hx => (hsp_s1 x hx).2.1) (i0_ctrl_p8 hsp₁).2 hy1_1A).1
              have hya1 := (K.i1a_spec hy1_1A).1
              rcases hcase with h2P | ⟨h1N, h2N⟩
              · by_cases h1P : majz₁ = cz₁
                · exact two_out_coord_cannot_force_output_p8 K.Cmat K.hCmat j₁ j₂ js₁ h12_ne (Ne.symm hjs1_1) (Ne.symm hjs1_2)
                    (K.coordOf (K.yUOf (K.leafNN (K.gOut j₁)))) hya1 (!(K.majOutOf j₂)) (!(K.majOutOf js₁)) (K.cInOf (K.yUOf (K.leafNN (K.gOut j₁)))) (!(K.majOutOf j₁))
                    fun x hx hm2 hms1 hxy => (hsp_s1 x hx).2.1 hms1 (by
                      have hev : K.P.trace (encodeSecpPoint (x • Secp256k1.gen)) (.gate e) = !ce₁ := by
                        rw [hce]; exact ((hsp₂' _).mp (h2P.symm ▸ ((hp₂ x hx).1.mp hm2).2)).1
                      rw [← h1P]; exact (hsp₁ _).mpr ⟨hev, (K.i1a_ctrl_in hy1_1A _ hxy).trans hmy1⟩)
                · exact out_coord_cannot_force_output_p8 K.Cmat K.hCmat j₁ j₂ h12_ne
                    (K.coordOf (K.yUOf (K.leafNN (K.gOut j₁)))) hya1 (!(K.majOutOf j₂)) (K.cInOf (K.yUOf (K.leafNN (K.gOut j₁)))) (K.majOutOf j₁)
                    fun x hx hm2 hxy => (hp₁ x hx).2.2 (by
                      have hev : K.P.trace (encodeSecpPoint (x • Secp256k1.gen)) (.gate e) = !ce₁ := by
                        rw [hce]; exact ((hsp₂' _).mp (h2P.symm ▸ ((hp₂ x hx).1.mp hm2).2)).1
                      have h := (hsp₁ _).mpr ⟨hev, (K.i1a_ctrl_in hy1_1A _ hxy).trans hmy1⟩; rw [bool_eq_not_of_ne_p8 h1P, Bool.not_not] at h; exact h)
              · exact two_out_coord_cannot_force_output_p8 K.Cmat K.hCmat j₁ j₂ js₂ h12_ne (Ne.symm hjs2_1) (Ne.symm hjs2_2)
                  (K.coordOf (K.yUOf (K.leafNN (K.gOut j₁)))) hya1 (K.majOutOf j₂) (!(K.majOutOf js₂)) (K.cInOf (K.yUOf (K.leafNN (K.gOut j₁)))) (K.majOutOf j₁)
                  fun x hx hm2 hms2 hxy => (hp₁ x hx).2.2 (by
                    have hev : K.P.trace (encodeSecpPoint (x • Secp256k1.gen)) (.gate e) = !ce₁ := by
                      rw [hce]; exact ((hsp₂' _).mp (by rw [h2N, Bool.not_not]; exact (hsp_s2 x hx).2.2 hms2 hm2)).1
                    have h := (hsp₁ _).mpr ⟨hev, (K.i1a_ctrl_in hy1_1A _ hxy).trans hmy1⟩; rw [h1N, Bool.not_not] at h; exact h)
        · -- Opposite ce (ce₁ ≠ ce₂): u₁ forces e = !ce₁ = ce₂, killing u₂ via {j₁, js₁, j₂, js₂}!
          have hnce : (!ce₁) = ce₂ := (bool_eq_not_of_ne_p8 (Ne.symm hce)).symm
          let J : Finset (Fin 256) := {j₁, js₁, j₂, js₂}
          let f : Fin 256 → Bool := fun i =>
            if i = j₁ then (if majz₁ = cz₁ then !(K.majOutOf j₁) else K.majOutOf j₁)
            else if i = js₁ then !(K.majOutOf js₁)
            else if i = j₂ then (if majz₂ = cz₂ then !(K.majOutOf j₂) else K.majOutOf j₂)
            else !(K.majOutOf js₂)
          exact all_k_outputs_forbid_p8 K.Cmat K.hCmat J (card_insert4_le_10_p8 j₁ js₁ j₂ js₂) f fun x hx hf => by
            have hf1v : K.Cmat.eval (encodeSecpPoint (x • Secp256k1.gen)) j₁ = if majz₁ = cz₁ then !(K.majOutOf j₁) else K.majOutOf j₁ := by simpa [f] using hf j₁ (by simp [J])
            have hfs1v : K.Cmat.eval (encodeSecpPoint (x • Secp256k1.gen)) js₁ = !(K.majOutOf js₁) := by simpa [f, hjs1_1] using hf js₁ (by simp [J])
            have hf2v : K.Cmat.eval (encodeSecpPoint (x • Secp256k1.gen)) j₂ = if majz₂ = cz₂ then !(K.majOutOf j₂) else K.majOutOf j₂ := by simpa [f, Ne.symm h12_ne, Ne.symm hjs1_2] using hf j₂ (by simp [J])
            have hfs2v : K.Cmat.eval (encodeSecpPoint (x • Secp256k1.gen)) js₂ = !(K.majOutOf js₂) := by simpa [f, hjs2_1, Ne.symm hjs12, hjs2_2] using hf js₂ (by simp [J])
            have he_ce2 : K.P.trace (encodeSecpPoint (x • Secp256k1.gen)) (.gate e) = ce₂ := by
              rw [← hnce]; by_cases h1P : majz₁ = cz₁
              · simp only [h1P, ↓reduceIte] at hf1v; exact ((hsp₁ _).mp (h1P.symm ▸ ((hp₁ x hx).1.mp hf1v).2)).1
              · simp only [h1P, ↓reduceIte] at hf1v
                exact ((hsp₁ _).mp (by rw [bool_eq_not_of_ne_p8 h1P, Bool.not_not]; exact (hsp_s1 x hx).2.2 hfs1v hf1v)).1
            by_cases h2P : majz₂ = cz₂
            · simp only [h2P, ↓reduceIte] at hf2v
              have hbad := (hp₂ x hx).2.2 (((i0_ctrl_p8 hsp₂').1 _ he_ce2).trans h2P)
              rw [hf2v] at hbad; cases hm0 : K.majOutOf j₂ <;> rw [hm0] at hbad <;> cases hbad
            · simp only [h2P, ↓reduceIte] at hf2v
              have hbad := (hsp_s2 x hx).2.1 hfs2v (((i0_ctrl_p8 hsp₂').1 _ he_ce2).trans (bool_eq_not_of_ne_p8 h2P))
              rw [hf2v] at hbad; cases hm0 : K.majOutOf j₂ <;> rw [hm0] at hbad <;> cases hbad
      intro u₁ h1 u₂ h2 he_eq; by_contra hhub_ne
      have hne : u₁ ≠ u₂ := fun h => hhub_ne (by rw [h])
      have hl_ne : K.leafNN u₁ ≠ K.leafNN u₂ := fun h => hne (K.ann_hi_leaf_inj (Finset.mem_filter.mp (hLe0_spec u₁ h1).2.1).1 (Finset.mem_filter.mp (hLe0_spec u₂ h2).2.1).1 h)
      rcases lt_or_gt_of_ne hl_ne with hlt | hgt
      · exact hdiff_lt u₁ h1 u₂ h2 he_eq hhub_ne hlt
      · exact hdiff_lt u₂ h2 u₁ h1 he_eq.symm (Ne.symm hhub_ne) hgt
    -- Claim 2: For every e ∈ U, fiber F(e) has card ≤ 2!
    have hfib2 : ∀ e ∈ K.U, (L_e0.filter fun u => K.eUOf (K.leafNN u) = e).card ≤ 2 := by
      intro e _; by_contra hgt
      obtain ⟨a, ha, b, hb, c, hc, hab, hac, hbc⟩ := Finset.two_lt_card.mp (by omega : 2 < (L_e0.filter fun u => K.eUOf (K.leafNN u) = e).card)
      -- Sort {a, b, c} by leafNN:
      have hsort : ∃ u₁ u₂ u₃ : Fin s,
          u₁ ∈ L_e0 ∧ K.eUOf (K.leafNN u₁) = e ∧ u₂ ∈ L_e0 ∧ K.eUOf (K.leafNN u₂) = e ∧ u₃ ∈ L_e0 ∧ K.eUOf (K.leafNN u₃) = e ∧
          u₁ ≠ u₂ ∧ u₁ ≠ u₃ ∧ u₂ ≠ u₃ ∧ (K.leafNN u₁).val < (K.leafNN u₂).val ∧ (K.leafNN u₂).val < (K.leafNN u₃).val := by
        have hlt_ne : ∀ x y : Fin s, x ∈ L_e0 → y ∈ L_e0 → x ≠ y → (K.leafNN x).val < (K.leafNN y).val ∨ (K.leafNN y).val < (K.leafNN x).val := by
          intro x y hx hy hne
          have hne_l : K.leafNN x ≠ K.leafNN y := fun h => hne (K.ann_hi_leaf_inj (Finset.mem_filter.mp (hLe0_spec x hx).2.1).1 (Finset.mem_filter.mp (hLe0_spec y hy).2.1).1 h)
          rcases lt_or_gt_of_ne hne_l with h | h <;> [exact Or.inl h; exact Or.inr h]
        rcases Finset.mem_filter.mp ha with ⟨haL, hea⟩; rcases Finset.mem_filter.mp hb with ⟨hbL, heb⟩; rcases Finset.mem_filter.mp hc with ⟨hcL, hec⟩
        rcases hlt_ne a b haL hbL hab with h1 | h1 <;> rcases hlt_ne b c hbL hcL hbc with h2 | h2 <;> rcases hlt_ne a c haL hcL hac with h3 | h3
        · exact ⟨a, b, c, haL, hea, hbL, heb, hcL, hec, hab, hac, hbc, h1, h2⟩
        · omega
        · exact ⟨a, c, b, haL, hea, hcL, hec, hbL, heb, hac, hab, Ne.symm hbc, h3, h2⟩
        · exact ⟨c, a, b, hcL, hec, haL, hea, hbL, heb, Ne.symm hac, Ne.symm hbc, hab, h3, h1⟩
        · exact ⟨b, a, c, hbL, heb, haL, hea, hcL, hec, Ne.symm hab, hbc, hac, h1, h3⟩
        · exact ⟨b, c, a, hbL, heb, hcL, hec, haL, hea, hbc, Ne.symm hab, Ne.symm hac, h2, h3⟩
        · omega
        · exact ⟨c, b, a, hcL, hec, hbL, heb, haL, hea, Ne.symm hbc, Ne.symm hac, Ne.symm hab, h2, h1⟩
      obtain ⟨u₁, u₂, u₃, h1L, he₁, h2L, he₂, h3L, he₃, h12, h13, h23, hlt12, hlt23⟩ := hsort
      have hh12 : K.hubNN u₁ = K.hubNN u₂ := hsame_hub u₁ h1L u₂ h2L (he₁.trans he₂.symm)
      have hh13 : K.hubNN u₁ = K.hubNN u₃ := hsame_hub u₁ h1L u₃ h3L (he₁.trans he₃.symm)
      obtain ⟨_, hu₁0A, _, _, hy₁ch, hy₁m⟩ := hLe0_spec u₁ h1L
      obtain ⟨_, hu₂0A, _, _, hy₂ch, hy₂m⟩ := hLe0_spec u₂ h2L
      obtain ⟨_, hu₃0A, _, _, hy₃ch, hy₃m⟩ := hLe0_spec u₃ h3L
      obtain ⟨j₁, ch₁, cz₁, cy₁, majz₁, rfl, hsp₁, hp₁, hsib₁, _⟩ := hLe0_canon u₁ h1L
      obtain ⟨j₂, ch₂, cz₂, cy₂, majz₂, rfl, hsp₂, hp₂, hsib₂, _⟩ := hLe0_canon u₂ h2L
      obtain ⟨j₃, ch₃, cz₃, cy₃, majz₃, rfl, hsp₃, hp₃, hsib₃, _⟩ := hLe0_canon u₃ h3L
      have hj12 : j₁ ≠ j₂ := fun h => h12 (congrArg K.gOut h)
      have hj13 : j₁ ≠ j₃ := fun h => h13 (congrArg K.gOut h)
      have hj23 : j₂ ≠ j₃ := fun h => h23 (congrArg K.gOut h)
      have hread_hub : ∀ u ∈ K.A_NN_hi, K.leftChild u = K.hubNN u ∨ K.rightChild u = K.hubNN u := fun u hu => by
        rcases K.ann_star.2.2 u hu with ⟨hL, _, _, _⟩ | ⟨_, _, hLn, _⟩ <;> [exact Or.inl (by dsimp only [hubNN]; split_ifs; rfl); exact Or.inr (by dsimp only [hubNN]; split_ifs; rfl)]
      have hu₁NN := (Finset.mem_sdiff.mp (Finset.mem_filter.mp hu₁0A).1).1
      have hu₂NN := (Finset.mem_sdiff.mp (Finset.mem_filter.mp hu₂0A).1).1
      have hu₃NN := (Finset.mem_sdiff.mp (Finset.mem_filter.mp hu₃0A).1).1
      have hch12 : ch₁ = ch₂ := K.hub_same_ctrl (Finset.mem_filter.mp hu₁NN).1 (Finset.mem_filter.mp hu₂NN).1 h12 rfl rfl
        (fun x hx => (hp₁ x hx).2.1) (fun x hx hm => by rw [hh12]; exact ((hp₂ x hx).1.mp hm).1)
      have hch13 : ch₁ = ch₃ := K.hub_same_ctrl (Finset.mem_filter.mp hu₁NN).1 (Finset.mem_filter.mp hu₃NN).1 h13 rfl rfl
        (fun x hx => (hp₁ x hx).2.1) (fun x hx hm => by rw [hh13]; exact ((hp₃ x hx).1.mp hm).1)
      have hsp₁' : ∀ xb, K.P.trace xb (.gate (K.leafNN (K.gOut j₁))) = !majz₁ ↔ (K.P.trace xb (.gate e) = !(K.ceUOf (K.leafNN (K.gOut j₁))) ∧ K.P.trace xb (.gate (K.yUOf (K.leafNN (K.gOut j₁)))) = !cy₁) := fun xb => by rw [← he₁]; exact hsp₁ xb
      have hsp₂' : ∀ xb, K.P.trace xb (.gate (K.leafNN (K.gOut j₂))) = !majz₂ ↔ (K.P.trace xb (.gate e) = !(K.ceUOf (K.leafNN (K.gOut j₂))) ∧ K.P.trace xb (.gate (K.yUOf (K.leafNN (K.gOut j₂)))) = !cy₂) := fun xb => by rw [← he₂]; exact hsp₂ xb
      have hsp₃' : ∀ xb, K.P.trace xb (.gate (K.leafNN (K.gOut j₃))) = !majz₃ ↔ (K.P.trace xb (.gate e) = !(K.ceUOf (K.leafNN (K.gOut j₃))) ∧ K.P.trace xb (.gate (K.yUOf (K.leafNN (K.gOut j₃)))) = !cy₃) := fun xb => by rw [← he₃]; exact hsp₃ xb
      -- Helper: a Type-P gate on hub h kills ANY other gate on hub h!
      have hP_kills_same : ∀ (u_p u_t : Fin s) (j_p j_t : Fin 256) (ch_t cz_p cz_t cy_t majz_t : Bool),
          u_p ∈ L_e0 → u_t ∈ L_e0 → u_p = K.gOut j_p → u_t = K.gOut j_t → j_p ≠ j_t →
          K.hubNN u_p = K.hubNN u_t → K.eUOf (K.leafNN u_p) = e → K.eUOf (K.leafNN u_t) = e →
          (∀ x : ZMod Secp256k1.n, x ≠ 0 → K.Cmat.eval (encodeSecpPoint (x • Secp256k1.gen)) j_p = !(K.majOutOf j_p) →
            K.P.trace (encodeSecpPoint (x • Secp256k1.gen)) (.gate e) = !(K.ceUOf (K.leafNN u_p)) ∧
            K.P.trace (encodeSecpPoint (x • Secp256k1.gen)) (.gate (K.hubNN u_t)) = !ch_t) →
          (∀ x : ZMod Secp256k1.n, x ≠ 0 →
            (K.Cmat.eval (encodeSecpPoint (x • Secp256k1.gen)) j_t = !(K.majOutOf j_t) ↔
              (K.P.trace (encodeSecpPoint (x • Secp256k1.gen)) (.gate (K.hubNN u_t)) = !ch_t ∧
               K.P.trace (encodeSecpPoint (x • Secp256k1.gen)) (.gate (K.leafNN u_t)) = !cz_t)) ∧
            (K.P.trace (encodeSecpPoint (x • Secp256k1.gen)) (.gate (K.leafNN u_t)) = cz_t →
              K.Cmat.eval (encodeSecpPoint (x • Secp256k1.gen)) j_t = K.majOutOf j_t)) →
          (∀ xb : Fin 513 → Bool, K.P.trace xb (.gate (K.leafNN u_t)) = !majz_t ↔
            (K.P.trace xb (.gate e) = !(K.ceUOf (K.leafNN u_t)) ∧ K.P.trace xb (.gate (K.yUOf (K.leafNN u_t))) = !cy_t)) →
          False := by
        intro u_p u_t j_p j_t ch_t _ cz_t cy_t majz_t hpL htL rfl rfl hjpt hhub_pt _ _ hf_p hpt hspt
        have hut0A := (hLe0_spec (K.gOut j_t) htL).2.1
        have hupNN := (Finset.mem_sdiff.mp (Finset.mem_filter.mp (hLe0_spec (K.gOut j_p) hpL).2.1).1).1
        have hyt_ch := (hLe0_spec (K.gOut j_t) htL).2.2.2.2.1
        have hyt_m := (hLe0_spec (K.gOut j_t) htL).2.2.2.2.2
        have hps_t : ∀ x : ZMod Secp256k1.n, x ≠ 0 → K.Cmat.eval (encodeSecpPoint (x • Secp256k1.gen)) j_p = !(K.majOutOf j_p) →
            K.P.trace (encodeSecpPoint (x • Secp256k1.gen)) (.gate (K.leafNN (K.gOut j_t))) = !cz_t →
            K.Cmat.eval (encodeSecpPoint (x • Secp256k1.gen)) j_t = !(K.majOutOf j_t) :=
          fun x hx hmp hz => (hpt x hx).1.mpr ⟨(hf_p x hx hmp).2, hz⟩
        by_cases hce : K.ceUOf (K.leafNN (K.gOut j_p)) = K.ceUOf (K.leafNN (K.gOut j_t))
        · rcases hyt_m with hytZP | hyt1A
          · obtain ⟨j', cy', _, hne', _, hsp'⟩ := K.pzr_ctrl_canon hytZP (K.gOut j_t) (havoid_self hut0A hyt_ch)
            have hjt' : j_t ≠ j' := fun h => hne' (congrArg K.gOut h.symm)
            have hcy_eq := hpzr_eq hut0A rfl hjt' hjpt (fun x hx => (hpt x hx).2) hps_t (i0_ctrl_p8 hspt).2 (fun x hx => (hsp' x hx).2)
            let J : Finset (Fin 256) := {j_t, j_p, j'}
            let f : Fin 256 → Bool := fun i => if i = j_t then (if majz_t = cz_t then K.majOutOf j_t else !(K.majOutOf j_t)) else !(K.majOutOf i)
            exact all_k_outputs_forbid_p8 K.Cmat K.hCmat J (card_insert3_le_10_p8 j_t j_p j') f fun x hx hf => by
              have hftv : K.Cmat.eval (encodeSecpPoint (x • Secp256k1.gen)) j_t = if majz_t = cz_t then K.majOutOf j_t else !(K.majOutOf j_t) := by simpa [f] using hf j_t (by simp [J])
              have hfpv : K.Cmat.eval (encodeSecpPoint (x • Secp256k1.gen)) j_p = !(K.majOutOf j_p) := by simpa [f, hjpt] using hf j_p (by simp [J])
              have hf'v : K.Cmat.eval (encodeSecpPoint (x • Secp256k1.gen)) j' = !(K.majOutOf j') := by simpa [f, Ne.symm hjt'] using hf j' (by simp [J])
              have hev : K.P.trace (encodeSecpPoint (x • Secp256k1.gen)) (.gate e) = !(K.ceUOf (K.leafNN (K.gOut j_t))) := hce ▸ (hf_p x hx hfpv).1
              have hyv := hcy_eq ▸ (hsp' x hx).2 hf'v
              by_cases hmzt : majz_t = cz_t
              · simp only [hmzt, ↓reduceIte] at hftv
                have hbad := hps_t x hx hfpv (by rw [← hmzt]; exact (hspt _).mpr ⟨hev, hyv⟩)
                rw [hftv] at hbad; cases hm0 : K.majOutOf j_t <;> rw [hm0] at hbad <;> cases hbad
              · simp only [hmzt, ↓reduceIte] at hftv
                have hbad := (hpt x hx).2 (by have h := (hspt _).mpr ⟨hev, hyv⟩; rw [bool_eq_not_of_ne_p8 hmzt, Bool.not_not] at h; exact h)
                rw [hftv] at hbad; cases hm0 : K.majOutOf j_t <;> rw [hm0] at hbad <;> cases hbad
          · have hmyt := (hi1a_ok hut0A rfl hupNN hjpt (fun x hx => (hpt x hx).2) hps_t (i0_ctrl_p8 hspt).2 hyt1A).1
            have hyta1 := (K.i1a_spec hyt1A).1
            by_cases hmzt : majz_t = cz_t
            · exact out_coord_cannot_force_output_p8 K.Cmat K.hCmat j_t j_p (Ne.symm hjpt) (K.coordOf (K.yUOf (K.leafNN (K.gOut j_t)))) hyta1 (!(K.majOutOf j_p)) (K.cInOf (K.yUOf (K.leafNN (K.gOut j_t)))) (!(K.majOutOf j_t))
                fun x hx hmp hxy => hps_t x hx hmp (by rw [← hmzt]; exact (hspt _).mpr ⟨hce ▸ (hf_p x hx hmp).1, (K.i1a_ctrl_in hyt1A _ hxy).trans hmyt⟩)
            · exact out_coord_cannot_force_output_p8 K.Cmat K.hCmat j_t j_p (Ne.symm hjpt) (K.coordOf (K.yUOf (K.leafNN (K.gOut j_t)))) hyta1 (!(K.majOutOf j_p)) (K.cInOf (K.yUOf (K.leafNN (K.gOut j_t)))) (K.majOutOf j_t)
                fun x hx hmp hxy => (hpt x hx).2 (by have h := (hspt _).mpr ⟨hce ▸ (hf_p x hx hmp).1, (K.i1a_ctrl_in hyt1A _ hxy).trans hmyt⟩; rw [bool_eq_not_of_ne_p8 hmzt, Bool.not_not] at h; exact h)
        · have hnce : (!(K.ceUOf (K.leafNN (K.gOut j_p)))) = K.ceUOf (K.leafNN (K.gOut j_t)) := (bool_eq_not_of_ne_p8 (Ne.symm hce)).symm
          obtain ⟨k, hlo, hhi, hkp, hkt⟩ := all4_output_pair_p8 j_p j_t hjpt (!(K.majOutOf j_p)) (if majz_t = cz_t then !(K.majOutOf j_t) else K.majOutOf j_t)
          have hne0 := zmod_ne_zero_of_unique_range_p8 hlo hhi
          have hmp : K.Cmat.eval (encodeSecpPoint ((k : ZMod Secp256k1.n) • Secp256k1.gen)) j_p = !(K.majOutOf j_p) := by
            rw [exact_b2_eval_at_unique_p8 K.Cmat K.hCmat hlo hhi j_p, hkp]
          have he_ce : K.P.trace (encodeSecpPoint ((k : ZMod Secp256k1.n) • Secp256k1.gen)) (.gate e) = K.ceUOf (K.leafNN (K.gOut j_t)) :=
            (hf_p _ hne0 hmp).1.trans hnce
          by_cases hmzt : majz_t = cz_t
          · simp only [hmzt, ↓reduceIte] at hkt
            have hf := (hpt _ hne0).2 (((i0_ctrl_p8 hspt).1 _ he_ce).trans hmzt)
            rw [exact_b2_eval_at_unique_p8 K.Cmat K.hCmat hlo hhi j_t, hkt] at hf; cases hm0 : K.majOutOf j_t <;> rw [hm0] at hf <;> cases hf
          · simp only [hmzt, ↓reduceIte] at hkt
            have hf := hps_t _ hne0 hmp (((i0_ctrl_p8 hspt).1 _ he_ce).trans (bool_eq_not_of_ne_p8 hmzt))
            rw [exact_b2_eval_at_unique_p8 K.Cmat K.hCmat hlo hhi j_t, hkt] at hf; cases hm0 : K.majOutOf j_t <;> rw [hm0] at hf <;> cases hf
      -- Eliminate Type P for all three:
      have hN1 : majz₁ = !cz₁ := by
        by_contra h; have h1P := bool_eq_of_ne_not_p8 h
        exact hP_kills_same (K.gOut j₁) (K.gOut j₂) j₁ j₂ ch₂ cz₁ cz₂ cy₂ majz₂ h1L h2L rfl rfl hj12 hh12 he₁ he₂
          (fun x hx hm => ⟨((hsp₁' _).mp (h1P.symm ▸ ((hp₁ x hx).1.mp hm).2)).1, by rw [← hh12, ← hch12]; exact ((hp₁ x hx).1.mp hm).1⟩)
          (fun x hx => ⟨(hp₂ x hx).1, (hp₂ x hx).2.2⟩) hsp₂'
      have hN2 : majz₂ = !cz₂ := by
        by_contra h; have h2P := bool_eq_of_ne_not_p8 h
        exact hP_kills_same (K.gOut j₂) (K.gOut j₁) j₂ j₁ ch₁ cz₂ cz₁ cy₁ majz₁ h2L h1L rfl rfl (Ne.symm hj12) hh12.symm he₂ he₁
          (fun x hx hm => ⟨((hsp₂' _).mp (h2P.symm ▸ ((hp₂ x hx).1.mp hm).2)).1, by rw [hh12, hch12]; exact ((hp₂ x hx).1.mp hm).1⟩)
          (fun x hx => ⟨(hp₁ x hx).1, (hp₁ x hx).2.2⟩) hsp₁'
      have hN3 : majz₃ = !cz₃ := by
        by_contra h; have h3P := bool_eq_of_ne_not_p8 h
        exact hP_kills_same (K.gOut j₃) (K.gOut j₁) j₃ j₁ ch₁ cz₃ cz₁ cy₁ majz₁ h3L h1L rfl rfl (Ne.symm hj13) hh13.symm he₃ he₁
          (fun x hx hm => ⟨((hsp₃' _).mp (h3P.symm ▸ ((hp₃ x hx).1.mp hm).2)).1, by rw [hh13, hch13]; exact ((hp₃ x hx).1.mp hm).1⟩)
          (fun x hx => ⟨(hp₁ x hx).1, (hp₁ x hx).2.2⟩) hsp₁'
      -- Now all three are Type N! Check ce₃ = ce₁ (using u₂ as hub witness!):
      have hce31 : K.ceUOf (K.leafNN (K.gOut j₃)) = K.ceUOf (K.leafNN (K.gOut j₁)) := by
        by_contra hne_ce
        have hnce : (!(K.ceUOf (K.leafNN (K.gOut j₃)))) = K.ceUOf (K.leafNN (K.gOut j₁)) := (bool_eq_not_of_ne_p8 (Ne.symm hne_ce)).symm
        obtain ⟨k, hlo, hhi, hk1, hk2, hk3⟩ := all8_output_triple_p8 j₁ j₂ j₃ hj12 hj13 hj23 (K.majOutOf j₁) (!(K.majOutOf j₂)) (K.majOutOf j₃)
        have hne0 := zmod_ne_zero_of_unique_range_p8 hlo hhi
        have hh2 : K.P.trace (encodeSecpPoint ((k : ZMod Secp256k1.n) • Secp256k1.gen)) (.gate (K.hubNN (K.gOut j₁))) = !ch₁ := by
          rw [hh12, hch12]; exact ((hp₂ _ hne0).1.mp (by rw [exact_b2_eval_at_unique_p8 K.Cmat K.hCmat hlo hhi j₂, hk2])).1
        have hz3 : K.P.trace (encodeSecpPoint ((k : ZMod Secp256k1.n) • Secp256k1.gen)) (.gate (K.leafNN (K.gOut j₃))) = cz₃ := by
          by_contra hnz; have hbad := (hp₃ _ hne0).1.mpr ⟨by rw [← hh13, ← hch13]; exact hh2, bool_eq_not_of_ne_p8 hnz⟩
          rw [exact_b2_eval_at_unique_p8 K.Cmat K.hCmat hlo hhi j₃, hk3] at hbad; cases hm0 : K.majOutOf j₃ <;> rw [hm0] at hbad <;> cases hbad
        have hev : K.P.trace (encodeSecpPoint ((k : ZMod Secp256k1.n) • Secp256k1.gen)) (.gate e) = K.ceUOf (K.leafNN (K.gOut j₁)) :=
          (((hsp₃' _).mp (by rw [hN3, Bool.not_not]; exact hz3)).1).trans hnce
        have hbad := (hp₁ _ hne0).1.mpr ⟨hh2, ((i0_ctrl_p8 hsp₁').1 _ hev).trans hN1⟩
        rw [exact_b2_eval_at_unique_p8 K.Cmat K.hCmat hlo hhi j₁, hk1] at hbad; cases hm0 : K.majOutOf j₁ <;> rw [hm0] at hbad <;> cases hbad
      -- Now u₃ (Type N) + u₂ (hub witness) force e = !ce₁, killing u₁ (since y₁ < leafNN u₁ < leafNN u₂ < leafNN u₃)!
      have h32_forces_e : ∀ x : ZMod Secp256k1.n, x ≠ 0 →
          K.Cmat.eval (encodeSecpPoint (x • Secp256k1.gen)) j₃ = K.majOutOf j₃ →
          K.Cmat.eval (encodeSecpPoint (x • Secp256k1.gen)) j₂ = !(K.majOutOf j₂) →
          K.P.trace (encodeSecpPoint (x • Secp256k1.gen)) (.gate e) = !(K.ceUOf (K.leafNN (K.gOut j₁))) := fun x hx hm3 hm2 => by
        rw [← hce31]
        have hh2 : K.P.trace (encodeSecpPoint (x • Secp256k1.gen)) (.gate (K.hubNN (K.gOut j₃))) = !ch₃ := by
          rw [← hh13, ← hch13, hh12, hch12]; exact ((hp₂ x hx).1.mp hm2).1
        have hz3 : K.P.trace (encodeSecpPoint (x • Secp256k1.gen)) (.gate (K.leafNN (K.gOut j₃))) = cz₃ := by
          by_contra hnz; have hbad := (hp₃ x hx).1.mpr ⟨hh2, bool_eq_not_of_ne_p8 hnz⟩
          rw [hm3] at hbad; cases hm0 : K.majOutOf j₃ <;> rw [hm0] at hbad <;> cases hbad
        exact ((hsp₃' _).mp (by rw [hN3, Bool.not_not]; exact hz3)).1
      have h2_sib1 : ∀ x : ZMod Secp256k1.n, x ≠ 0 → K.Cmat.eval (encodeSecpPoint (x • Secp256k1.gen)) j₂ = !(K.majOutOf j₂) →
          K.P.trace (encodeSecpPoint (x • Secp256k1.gen)) (.gate (K.leafNN (K.gOut j₁))) = !cz₁ →
          K.Cmat.eval (encodeSecpPoint (x • Secp256k1.gen)) j₁ = !(K.majOutOf j₁) := fun x hx hm2 hz =>
        (hp₁ x hx).1.mpr ⟨by rw [hh12, hch12]; exact ((hp₂ x hx).1.mp hm2).1, hz⟩
      rcases hy₁m with hy1ZP | hy1_1A
      · have hy1_lt_z3 : (K.yUOf (K.leafNN (K.gOut j₁))).val < (K.leafNN (K.gOut j₃)).val := by
          have hsp := K.i0a_spec (Finset.mem_filter.mp hu₁0A).2
          have hlt : (K.yUOf (K.leafNN (K.gOut j₁))).val < (K.leafNN (K.gOut j₁)).val := by
            dsimp only [yUOf]; split_ifs <;> [exact hsp.2.2.2.2.1; exact hsp.2.2.2.1]
          exact lt_trans (lt_trans hlt hlt12) hlt23
        have hex_j' : ∃ (j' : Fin 256) (cy' : Bool), j' ≠ j₁ ∧ j' ≠ j₃ ∧
            ∀ x : ZMod Secp256k1.n, x ≠ 0 → K.Cmat.eval (encodeSecpPoint (x • Secp256k1.gen)) j' = !(K.majOutOf j') →
              K.P.trace (encodeSecpPoint (x • Secp256k1.gen)) (.gate (K.yUOf (K.leafNN (K.gOut j₁)))) = !cy' := by
          by_cases h_is_h : K.yUOf (K.leafNN (K.gOut j₁)) = K.hubNN (K.gOut j₁)
          · exact ⟨j₂, ch₂, Ne.symm hj12, hj23, fun x hx hm => by rw [h_is_h, hh12]; exact ((hp₂ x hx).1.mp hm).1⟩
          · obtain ⟨j', cy', _, hne1', hread', hsp'⟩ := K.pzr_ctrl_canon hy1ZP (K.gOut j₁) (havoid_self hu₁0A hy₁ch)
            have hne3' : K.gOut j' ≠ K.gOut j₃ := by
              intro heq; rw [heq] at hread'
              rcases K.ann_star.2.2 (K.gOut j₃) (Finset.mem_filter.mp hu₃0A).1 with ⟨hL, _, _, _⟩ | ⟨_, _, hLn, _⟩
              · rcases hread' with hl | hr
                · exact h_is_h (hl.symm.trans ((by dsimp only [hubNN]; split_ifs; rfl : K.hubNN (K.gOut j₃) = K.leftChild (K.gOut j₃)).symm.trans hh13.symm))
                · have hz3 : K.leafNN (K.gOut j₃) = K.rightChild (K.gOut j₃) := by dsimp only [leafNN]; split_ifs; rfl
                  rw [hz3, hr] at hy1_lt_z3; exact lt_irrefl _ hy1_lt_z3
              · rcases hread' with hl | hr
                · have hz3 : K.leafNN (K.gOut j₃) = K.leftChild (K.gOut j₃) := by dsimp only [leafNN]; split_ifs; rfl
                  rw [hz3, hl] at hy1_lt_z3; exact lt_irrefl _ hy1_lt_z3
                · exact h_is_h (hr.symm.trans ((by dsimp only [hubNN]; split_ifs; rfl : K.hubNN (K.gOut j₃) = K.rightChild (K.gOut j₃)).symm.trans hh13.symm))
            exact ⟨j', cy', fun h => hne1' (congrArg K.gOut h), fun h => hne3' (congrArg K.gOut h), fun x hx => (hsp' x hx).2⟩
        obtain ⟨j', cy', hj'1, hj'3, hsp'⟩ := hex_j'
        have hcy1_eq := hpzr_eq hu₁0A rfl (Ne.symm hj'1) (Ne.symm hj12) (fun x hx => (hp₁ x hx).2.2) h2_sib1 (i0_ctrl_p8 hsp₁').2 hsp'
        let J : Finset (Fin 256) := {j₁, j₂, j₃, j'}
        let f : Fin 256 → Bool := fun i => if i = j₁ then !(K.majOutOf j₁) else if i = j₃ then K.majOutOf j₃ else !(K.majOutOf i)
        exact all_k_outputs_forbid_p8 K.Cmat K.hCmat J (card_insert4_le_10_p8 j₁ j₂ j₃ j') f fun x hx hf => by
          have hf1v : K.Cmat.eval (encodeSecpPoint (x • Secp256k1.gen)) j₁ = !(K.majOutOf j₁) := by simpa [f] using hf j₁ (by simp [J])
          have hf2v : K.Cmat.eval (encodeSecpPoint (x • Secp256k1.gen)) j₂ = !(K.majOutOf j₂) := by simpa [f, Ne.symm hj12, hj23] using hf j₂ (by simp [J])
          have hf3v : K.Cmat.eval (encodeSecpPoint (x • Secp256k1.gen)) j₃ = K.majOutOf j₃ := by simpa [f, Ne.symm hj13] using hf j₃ (by simp [J])
          have hf'v : K.Cmat.eval (encodeSecpPoint (x • Secp256k1.gen)) j' = !(K.majOutOf j') := by simpa [f, hj'1, hj'3] using hf j' (by simp [J])
          have hbad := (hp₁ x hx).2.2 (by have h := (hsp₁' _).mpr ⟨h32_forces_e x hx hf3v hf2v, hcy1_eq ▸ hsp' x hx hf'v⟩; rw [hN1, Bool.not_not] at h; exact h)
          rw [hf1v] at hbad; cases hm0 : K.majOutOf j₁ <;> rw [hm0] at hbad <;> cases hbad
      · have hmy1 := (hi1a_ok hu₁0A rfl hu₂NN (Ne.symm hj12) (fun x hx => (hp₁ x hx).2.2) h2_sib1 (i0_ctrl_p8 hsp₁').2 hy1_1A).1
        exact two_out_coord_cannot_force_output_p8 K.Cmat K.hCmat j₁ j₃ j₂ hj13 hj12 (Ne.symm hj23)
          (K.coordOf (K.yUOf (K.leafNN (K.gOut j₁)))) (K.i1a_spec hy1_1A).1 (K.majOutOf j₃) (!(K.majOutOf j₂))
          (K.cInOf (K.yUOf (K.leafNN (K.gOut j₁)))) (K.majOutOf j₁) fun x hx hm3 hm2 hxy =>
          (hp₁ x hx).2.2 (by have h := (hsp₁' _).mpr ⟨h32_forces_e x hx hm3 hm2, (K.i1a_ctrl_in hy1_1A _ hxy).trans hmy1⟩; rw [hN1, Bool.not_not] at h; exact h)
    exact card_le_mul_of_fiber_le_p8 L_e0 K.U (fun u => K.eUOf (K.leafNN u)) 2 (fun u hu => (hLe0_spec u hu).2.2.1) hfib2
  have hpo := K.s_coll_bounds.2.2.2
  change A_rem.card ≤ _
  omega

private theorem no_pair_xor_list_p8
    (Cmat : B2Circuit 513 256) (hCmat : SolvesSecpExactB2 Cmat)
    (j₁ j₂ : Fin 256) (hj : j₁ ≠ j₂)
    (c0 : Bool) (L : List (Fin 513)) (hL1 : ∀ a ∈ L, 1 ≤ a.val) :
    ¬ (∀ x : ZMod Secp256k1.n, x ≠ 0 →
        b2z (xor (Cmat.eval (encodeSecpPoint (x • Secp256k1.gen)) j₁)
                 (Cmat.eval (encodeSecpPoint (x • Secp256k1.gen)) j₂)) =
        b2z c0 + (L.map fun a => b2z (encodeSecpPoint (x • Secp256k1.gen) a)).sum) := by
  intro hrel
  obtain ⟨ks, W, hrange, hW0, hWx, hWk⟩ := secp256k1_exact_dual800_orthogonality
  have hb2z_eq : ∀ b : Bool, b2z b = (if b then (1 : ZMod 2) else 0) := fun b => by cases b <;> rfl
  have hxor_z : ∀ a b : Bool, b2z (xor a b) = b2z a + b2z b := fun a b => by cases a <;> cases b <;> decide
  have hsum_L : ∀ (M : List (Fin 513)), (∀ a ∈ M, 1 ≤ a.val) →
      (∑ t : Fin 800, W j₁ t * (M.map fun a => b2z (encodeSecpPoint ((ks t : ZMod Secp256k1.n) • Secp256k1.gen) a)).sum) = 0 := by
    intro M
    induction M with
    | nil => intro _; simp
    | cons a tl ih =>
        intro hM
        have ha1 : 1 ≤ a.val := hM a (List.mem_cons_self ..)
        have htl1 : ∀ b ∈ tl, 1 ≤ b.val := fun b hb => hM b (List.mem_cons_of_mem a hb)
        simp only [List.map_cons, List.sum_cons, mul_add, Finset.sum_add_distrib]
        rw [ih htl1, add_zero]
        let a' : Fin 512 := ⟨a.val - 1, by omega⟩
        have ha_eq : (⟨a'.val + 1, by omega⟩ : Fin 513) = a := Fin.ext (by dsimp [a']; omega)
        have h0 := hWx j₁ a'
        rw [ha_eq] at h0
        simpa [hb2z_eq] using h0
  have heq : (∑ t : Fin 800, W j₁ t * b2z (xor ((ks t).testBit j₁.val) ((ks t).testBit j₂.val))) =
      (∑ t : Fin 800, W j₁ t * (b2z c0 + (L.map fun a => b2z (encodeSecpPoint ((ks t : ZMod Secp256k1.n) • Secp256k1.gen) a)).sum)) := by
    refine Finset.sum_congr rfl fun t _ => ?_
    congr 1
    have hlo := (hrange t).1; have hhi := (hrange t).2
    have hne0 := zmod_ne_zero_of_unique_range_p8 hlo hhi
    have ht := hrel (ks t : ZMod Secp256k1.n) hne0
    rw [exact_b2_eval_at_unique_p8 Cmat hCmat hlo hhi j₁, exact_b2_eval_at_unique_p8 Cmat hCmat hlo hhi j₂] at ht
    exact ht
  have hlhs : (∑ t : Fin 800, W j₁ t * b2z (xor ((ks t).testBit j₁.val) ((ks t).testBit j₂.val))) = (1 : ZMod 2) := by
    simp_rw [hxor_z, mul_add, Finset.sum_add_distrib, hb2z_eq]
    rw [hWk j₁ j₁, hWk j₁ j₂]; simp [hj.symm]
  have hrhs : (∑ t : Fin 800, W j₁ t * (b2z c0 + (L.map fun a => b2z (encodeSecpPoint ((ks t : ZMod Secp256k1.n) • Secp256k1.gen) a)).sum)) = 0 := by
    simp_rw [mul_add, Finset.sum_add_distrib]
    rw [hsum_L L hL1, add_zero, ← Finset.sum_mul, hW0 j₁, zero_mul]
  rw [hlhs, hrhs] at heq
  exact absurd heq (by decide)

private theorem out_finset3_513_cannot_force_output_p8
    (Cmat : B2Circuit 513 256) (hCmat : SolvesSecpExactB2 Cmat)
    (j j' : Fin 256) (hjj' : j ≠ j')
    (T : Finset (Fin 513)) (hT1 : ∀ a ∈ T, 1 ≤ a.val) (hT3 : T.card ≤ 3)
    (v' : Bool) (f : Fin 513 → Bool) (v : Bool) :
    ¬ (∀ x : ZMod Secp256k1.n, x ≠ 0 →
        Cmat.eval (encodeSecpPoint (x • Secp256k1.gen)) j' = v' →
        (∀ a ∈ T, encodeSecpPoint (x • Secp256k1.gen) a = f a) →
        Cmat.eval (encodeSecpPoint (x • Secp256k1.gen)) j = v) := by
  intro hforce
  have hc : T.card = 0 ∨ T.card = 1 ∨ T.card = 2 ∨ T.card = 3 := by omega
  rcases hc with h0 | h1 | h2 | h3
  · have hTe : T = ∅ := Finset.card_eq_zero.mp h0
    obtain ⟨k, hlo, hhi, hkj, hkj'⟩ := all4_output_pair_p8 j j' hjj' (!v) v'
    have hne0 := zmod_ne_zero_of_unique_range_p8 hlo hhi
    have hf := hforce _ hne0 (by rw [exact_b2_eval_at_unique_p8 Cmat hCmat hlo hhi j', hkj']) (by simp [hTe])
    rw [exact_b2_eval_at_unique_p8 Cmat hCmat hlo hhi j, hkj] at hf; cases v <;> cases hf
  · obtain ⟨a, rfl⟩ := Finset.card_eq_one.mp h1
    exact out_coord_cannot_force_output_p8 Cmat hCmat j j' hjj' a (hT1 a (by simp)) v' (f a) v
      fun x hx hj' ha => hforce x hx hj' (by simpa using ha)
  · obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.mp h2
    exact out_pair_coord_cannot_force_output_p8 Cmat hCmat j j' hjj' a b (hT1 a (by simp)) (hT1 b (by simp)) hab v' (f a) (f b) v
      fun x hx hj' ha hb => hforce x hx hj' fun d hd => by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hd; rcases hd with rfl | rfl <;> assumption
  · obtain ⟨a, b, c, hab, hac, hbc, rfl⟩ := Finset.card_eq_three.mp h3
    have ha1 := hT1 a (by simp); have hb1 := hT1 b (by simp); have hc1 := hT1 c (by simp)
    let a' : Fin 512 := ⟨a.val - 1, by omega⟩
    let b' : Fin 512 := ⟨b.val - 1, by omega⟩
    let c' : Fin 512 := ⟨c.val - 1, by omega⟩
    have ha_eq : (⟨a'.val + 1, by omega⟩ : Fin 513) = a := Fin.ext (by dsimp [a']; omega)
    have hb_eq : (⟨b'.val + 1, by omega⟩ : Fin 513) = b := Fin.ext (by dsimp [b']; omega)
    have hc_eq : (⟨c'.val + 1, by omega⟩ : Fin 513) = c := Fin.ext (by dsimp [c']; omega)
    have hab' : a' ≠ b' := fun h => hab (Fin.ext (by have := congrArg Fin.val h; dsimp [a', b'] at this; omega))
    have hac' : a' ≠ c' := fun h => hac (Fin.ext (by have := congrArg Fin.val h; dsimp [a', c'] at this; omega))
    have hbc' : b' ≠ c' := fun h => hbc (Fin.ext (by have := congrArg Fin.val h; dsimp [b', c'] at this; omega))
    obtain ⟨k, hlo, hhi, hkj, hkj', hka, hkb, hkc⟩ :=
      secp256k1_exact_all32_pair_output_triple_coord j j' hjj' a' b' c' hab' hac' hbc' (!v) v' (f a) (f b) (f c)
    rw [ha_eq] at hka; rw [hb_eq] at hkb; rw [hc_eq] at hkc
    have hne0 := zmod_ne_zero_of_unique_range_p8 hlo hhi
    have hf := hforce _ hne0 (by rw [exact_b2_eval_at_unique_p8 Cmat hCmat hlo hhi j', hkj']) fun d hd => by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hd; rcases hd with rfl | rfl | rfl <;> assumption
    rw [exact_b2_eval_at_unique_p8 Cmat hCmat hlo hhi j, hkj] at hf; cases v <;> cases hf

private theorem lmixChild_inj {s : ℕ} (K : P8Ctx s) :
    Set.InjOn K.lmixChild K.L_mix ∧ K.F_L.card = K.L_mix.card := by
  have hinj : Set.InjOn K.lmixChild K.L_mix := by
    intro u₁ hu₁ u₂ hu₂ heq; by_contra hne
    obtain ⟨j₁, v₁, a₁, c₁, rfl, ha1, hlr1, hev1⟩ := K.out_direct.2 u₁ hu₁
    obtain ⟨j₂, v₂, a₂, c₂, rfl, ha2, hlr2, hev2⟩ := K.out_direct.2 u₂ hu₂
    have hv1 : K.lmixChild (K.gOut j₁) = v₁ := by rcases hlr1 with ⟨p, q⟩ | ⟨p, q⟩ <;> simp [lmixChild, p, q]
    have hv2 : K.lmixChild (K.gOut j₂) = v₂ := by rcases hlr2 with ⟨p, q⟩ | ⟨p, q⟩ <;> simp [lmixChild, p, q]
    have hv_eq : v₁ = v₂ := hv1.symm.trans (heq.trans hv2)
    subst hv_eq
    have hjne : j₁ ≠ j₂ := fun h => hne (congrArg K.gOut h)
    apply no_pair_xor_list_p8 K.Cmat K.hCmat j₁ j₂ hjne (xor c₁ c₂) [a₁, a₂]
      (fun a ha => by simp only [List.mem_cons, List.not_mem_nil, or_false] at ha; rcases ha with rfl | rfl <;> assumption)
    intro x hx
    have h1 := hev1 x hx; have h2 := hev2 x hx
    rw [h1, h2]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
    generalize K.P.trace (encodeSecpPoint (x • Secp256k1.gen)) (.gate v₁) = vv
    generalize encodeSecpPoint (x • Secp256k1.gen) a₁ = xa1
    generalize encodeSecpPoint (x • Secp256k1.gen) a₂ = xa2
    cases c₁ <;> cases c₂ <;> cases vv <;> cases xa1 <;> cases xa2 <;> decide
  exact ⟨hinj, Finset.card_image_of_injOn hinj⟩

private theorem c1_slack {s : ℕ} (K : P8Ctx s) :
    256 ≤ s ∧
    K.I.card = s - 256 ∧
    K.A_out.card = K.A_MM.card + K.A_MN.card + K.A_NN.card ∧
    K.I_non1A.card = K.F_L.card + K.A_MN.card + K.A_NN.card + K.E_iso.card + K.H.card + K.U.card ∧
    K.I.card = K.I_2.card + K.S_1A.card + K.A_out.card + K.F_L.card + K.E_iso.card + K.H.card + K.U.card ∧
    K.I.card + K.A_out.card = K.P.nonlinearGateCount + K.I_2L.card + K.I_1L.card + K.I_0L.card ∧
    256 + K.R_1 ≤ K.I_2.card + K.S_1A.card + K.L_mix.card + K.I_1L.card := by
  have hs256 : 256 ≤ s := by
    have := Finset.card_le_univ K.O; rw [K.hO_card, Fintype.card_fin] at this; exact this
  have hI_card : K.I.card = s - 256 := by
    unfold I; rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin, K.hO_card]
  have hAout_part : K.A_out.card = K.A_MM.card + K.A_MN.card + K.A_NN.card := by
    have hunion : K.A_out = K.A_MM ∪ (K.A_MN ∪ K.A_NN) := by
      ext u; simp only [Finset.mem_union, A_MM, A_MN, A_NN, Finset.mem_filter]
      constructor
      · intro hu; by_cases hL : K.leftChild u ∈ K.I_1A <;> by_cases hR : K.rightChild u ∈ K.I_1A
        · exact Or.inl ⟨hu, hL, hR⟩
        · exact Or.inr (Or.inl ⟨hu, Or.inl ⟨hL, hR⟩⟩)
        · exact Or.inr (Or.inl ⟨hu, Or.inr ⟨hL, hR⟩⟩)
        · exact Or.inr (Or.inr ⟨hu, hL, hR⟩)
      · rintro (⟨hu, _⟩ | ⟨hu, _⟩ | ⟨hu, _⟩) <;> exact hu
    have hd1 : Disjoint K.A_MM (K.A_MN ∪ K.A_NN) := Finset.disjoint_left.mpr fun u h1 h2 => by
      rcases Finset.mem_filter.mp h1 with ⟨_, hL, hR⟩
      rcases Finset.mem_union.mp h2 with hMN | hNN
      · rcases (Finset.mem_filter.mp hMN).2 with ⟨_, hnR⟩ | ⟨hnL, _⟩ <;> [exact hnR hR; exact hnL hL]
      · exact (Finset.mem_filter.mp hNN).2.1 hL
    have hd2 : Disjoint K.A_MN K.A_NN := Finset.disjoint_left.mpr fun u h1 h2 => by
      rcases (Finset.mem_filter.mp h2).2 with ⟨hnL, hnR⟩
      rcases (Finset.mem_filter.mp h1).2 with ⟨hL, _⟩ | ⟨_, hR⟩ <;> [exact hnL hL; exact hnR hR]
    rw [hunion, Finset.card_union_of_disjoint hd1, Finset.card_union_of_disjoint hd2]; omega
  have hInon1A_card : K.I_non1A.card = K.F_L.card + K.A_MN.card + K.A_NN.card + K.E_iso.card + K.H.card + K.U.card := by
    have h5 := K.c5_pnn
    have hFL_sub : K.F_L ⊆ K.I_non1A := fun v hv => by
      rcases Finset.mem_image.mp hv with ⟨u, hu, rfl⟩; exact K.lmix_child_props.1 u hu
    have hZ_sub : K.Z_MN ⊆ K.I_non1A := fun v hv => (Finset.mem_sdiff.mp (h5.2.1 hv)).1
    have hP_sub : K.P_NN ⊆ K.I_non1A := fun v hv => (Finset.mem_sdiff.mp (h5.2.2.1 hv)).1
    have hsub : K.F_L ∪ (K.Z_MN ∪ K.P_NN) ⊆ K.I_non1A :=
      Finset.union_subset hFL_sub (Finset.union_subset hZ_sub hP_sub)
    have hun : K.I_non1A = (K.F_L ∪ (K.Z_MN ∪ K.P_NN)) ∪ K.U := (Finset.union_sdiff_of_subset hsub).symm
    have hdU : Disjoint (K.F_L ∪ (K.Z_MN ∪ K.P_NN)) K.U := Finset.disjoint_sdiff
    have hZP := Finset.card_union_of_disjoint h5.2.2.2.1
    have hFZP := Finset.card_union_of_disjoint h5.2.2.2.2
    have hU := Finset.card_union_of_disjoint hdU
    have hPcard := K.ann_star.1
    rw [← hun] at hU; omega
  have hI_decomp : K.I.card = K.I_2.card + K.S_1A.card + K.A_out.card + K.F_L.card + K.E_iso.card + K.H.card + K.U.card := by
    have hun : K.I = K.I_2 ∪ (K.I_1A ∪ K.I_non1A) := by
      ext v; simp only [Finset.mem_union, I_2, I_1A, I_non1A, I_1L, I_0, Finset.mem_filter]
      constructor
      · intro hvI
        have hle := gateDirectInputsP6_card_le_two_p8 K.P v
        have h012 : (gateDirectInputsP6 K.P v).card = 2 ∨ (gateDirectInputsP6 K.P v).card = 1 ∨ (gateDirectInputsP6 K.P v).card = 0 := by omega
        rcases h012 with h2 | h1 | h0
        · exact Or.inl ⟨hvI, h2⟩
        · rcases (isEssentialB2Op_iff_linear_or_andType _).mp (K.hnorm v).2 with hlin | hand
          · exact Or.inr (Or.inr (Or.inl ⟨hvI, h1, hlin⟩))
          · exact Or.inr (Or.inl ⟨hvI, h1, hand⟩)
        · exact Or.inr (Or.inr (Or.inr ⟨hvI, h0⟩))
      · rintro (⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩) <;> exact h
    have hd1 : Disjoint K.I_2 (K.I_1A ∪ K.I_non1A) := Finset.disjoint_left.mpr fun v h2 hrest => by
      have hc2 := (Finset.mem_filter.mp h2).2
      rcases Finset.mem_union.mp hrest with h1A | hnon
      · have hc1 := (Finset.mem_filter.mp h1A).2.1; omega
      · rcases Finset.mem_union.mp hnon with h1L | h0
        · have hc1 := (Finset.mem_filter.mp h1L).2.1; omega
        · have hc0 := (Finset.mem_filter.mp h0).2; omega
    have hd2 : Disjoint K.I_1A K.I_non1A := Finset.disjoint_left.mpr fun v h1A hnon => by
      rcases Finset.mem_filter.mp h1A with ⟨_, hc1, hand⟩
      rcases Finset.mem_union.mp hnon with h1L | h0
      · have hlin := (Finset.mem_filter.mp h1L).2.2; unfold isAndTypeB2Op at hand; simp [hlin] at hand
      · have hc0 := (Finset.mem_filter.mp h0).2; omega
    have hRsub : K.R_MM ⊆ K.I_1A := K.lmm_rmm_props.2.2.2.2.1
    have hI1A_card : K.I_1A.card = K.S_1A.card + K.A_MM.card := by
      have h1 : K.I_1A = K.R_MM ∪ K.S_1A := (Finset.union_sdiff_of_subset hRsub).symm
      have h2 := Finset.card_union_of_disjoint (s := K.R_MM) (t := K.S_1A) Finset.disjoint_sdiff
      rw [← h1, K.lmm_rmm_props.2.2.2.2.2.1] at h2; omega
    rw [hun, Finset.card_union_of_disjoint hd1, Finset.card_union_of_disjoint hd2]; omega
  have hnl_eq : K.I.card + K.A_out.card = K.P.nonlinearGateCount + K.I_2L.card + K.I_1L.card + K.I_0L.card := by
    let LinI : Finset (Fin s) := K.I.filter fun v => isLinearB2Op (K.P.lines v).op = true
    let AndI : Finset (Fin s) := K.I.filter fun v => isAndTypeB2Op (K.P.lines v).op = true
    have hI_part : K.I.card = AndI.card + LinI.card := by
      have hun : K.I = AndI ∪ LinI := by
        ext v; simp only [Finset.mem_union, AndI, LinI, Finset.mem_filter]
        constructor
        · intro hv; rcases (isEssentialB2Op_iff_linear_or_andType _).mp (K.hnorm v).2 with hlin | hand
          · exact Or.inr ⟨hv, hlin⟩
          · exact Or.inl ⟨hv, hand⟩
        · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
      have hd : Disjoint AndI LinI := Finset.disjoint_left.mpr fun v h1 h2 => by
        have ha := (Finset.mem_filter.mp h1).2; unfold isAndTypeB2Op at ha; simp [(Finset.mem_filter.mp h2).2] at ha
      rw [hun, Finset.card_union_of_disjoint hd]
    have hLinI : LinI.card = K.I_2L.card + K.I_1L.card + K.I_0L.card := by
      have hun : LinI = K.I_2L ∪ (K.I_1L ∪ K.I_0L) := by
        ext v; simp only [Finset.mem_union, LinI, I_2L, I_1L, I_0L, Finset.mem_filter]
        constructor
        · rintro ⟨hv, hlin⟩
          have hle := gateDirectInputsP6_card_le_two_p8 K.P v
          have h012 : (gateDirectInputsP6 K.P v).card = 2 ∨ (gateDirectInputsP6 K.P v).card = 1 ∨ (gateDirectInputsP6 K.P v).card = 0 := by omega
          rcases h012 with h2 | h1 | h0
          · exact Or.inl ⟨hv, h2, hlin⟩
          · exact Or.inr (Or.inl ⟨hv, h1, hlin⟩)
          · exact Or.inr (Or.inr ⟨hv, h0, hlin⟩)
        · rintro (⟨h, _, hl⟩ | ⟨h, _, hl⟩ | ⟨h, _, hl⟩) <;> exact ⟨h, hl⟩
      have hd1 : Disjoint K.I_2L (K.I_1L ∪ K.I_0L) := Finset.disjoint_left.mpr fun v h2 hr => by
        have c2 := (Finset.mem_filter.mp h2).2.1
        rcases Finset.mem_union.mp hr with h1 | h0
        · have c1 := (Finset.mem_filter.mp h1).2.1; omega
        · have c0 := (Finset.mem_filter.mp h0).2.1; omega
      have hd2 : Disjoint K.I_1L K.I_0L := Finset.disjoint_left.mpr fun v h1 h0 => by
        have c1 := (Finset.mem_filter.mp h1).2.1; have c0 := (Finset.mem_filter.mp h0).2.1; omega
      rw [hun, Finset.card_union_of_disjoint hd1, Finset.card_union_of_disjoint hd2]; omega
    have hNL : K.P.nonlinearGateCount = K.A_out.card + AndI.card := by
      unfold B2Program.nonlinearGateCount B2Program.nonlinearGates
      have heq : (Finset.univ.filter fun u : Fin s => isAndTypeB2Op (K.P.lines u).op = true) = K.A_out ∪ AndI := by
        ext u; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, A_out, AndI, I, Finset.mem_sdiff]
        by_cases huO : u ∈ K.O <;> simp [huO]
      have hd : Disjoint K.A_out AndI := Finset.disjoint_left.mpr fun u h1 h2 =>
        (Finset.mem_sdiff.mp (Finset.mem_filter.mp h2).1).2 (Finset.mem_filter.mp h1).1
      rw [heq, Finset.card_union_of_disjoint hd]
    omega
  have hc1 : 256 + K.R_1 ≤ K.I_2.card + K.S_1A.card + K.L_mix.card + K.I_1L.card := by
    have hAnd0 : ∀ u ∈ ((Finset.univ.image K.gOut).filter fun u => isAndTypeB2Op (K.P.lines u).op = true),
        (gateDirectInputsP6 K.P u).card = 0 := by
      intro u hu; rw [← K.hO_eq] at hu
      obtain ⟨hL, hR, _⟩ := K.aout_children_gates u hu
      unfold gateDirectInputsP6; rw [hL, hR]; simp
    have hAMM_sc : ∀ u ∈ K.A_MM, gateDirectInputsP6 K.P (K.rightChild u) = gateDirectInputsP6 K.P (K.leftChild u) := by
      intro u hu
      obtain ⟨hc, _, _⟩ := K.amm_props hu
      have hL1A := (Finset.mem_filter.mp hu).2.1; have hR1A := (Finset.mem_filter.mp hu).2.2
      rw [(K.i1a_spec hR1A).2.2.1, (K.i1a_spec hL1A).2.2.1, hc]
    have hLMM_sub : K.A_MM.image K.leftChild ⊆ ((Finset.univ \ Finset.univ.image K.gOut).filter fun v =>
        (gateDirectInputsP6 K.P v).card = 1 ∧ isAndTypeB2Op (K.P.lines v).op = true) := by
      rw [← K.hO_eq]
      exact fun v hv => (Finset.mem_sdiff.mp (K.lmm_rmm_props.2.2.2.1 hv)).1
    have hraw := b2_exact_c1_sdirect_p8 K.Cmat K.hCmat K.P K.neg K.gOut K.hnorm K.htrace_out
      K.leftChild K.rightChild hAnd0 K.A_MM hAMM_sc K.lmm_rmm_props.2.2.1 hLMM_sub
    dsimp only at hraw
    rw [← K.hO_eq] at hraw
    change 256 ≤ K.I_2.card + ((K.L_mix ∪ K.S_1A ∪ K.I_1L).biUnion (gateDirectInputsP6 K.P)).card at hraw
    have hS1A_bi : K.S_1A.biUnion (gateDirectInputsP6 K.P) = K.S_1A.image K.coordOf := by
      ext a; simp only [Finset.mem_biUnion, Finset.mem_image]
      constructor
      · rintro ⟨v, hv, ha⟩
        have hdir := (K.i1a_spec (Finset.mem_sdiff.mp hv).1).2.2.1
        rw [hdir, Finset.mem_singleton] at ha; exact ⟨v, hv, ha.symm⟩
      · rintro ⟨v, hv, rfl⟩
        have hdir := (K.i1a_spec (Finset.mem_sdiff.mp hv).1).2.2.1
        exact ⟨v, hv, by rw [hdir]; simp⟩
    have hLmix_bi : (K.L_mix.biUnion (gateDirectInputsP6 K.P)).card ≤ K.L_mix.card := by
      calc (K.L_mix.biUnion (gateDirectInputsP6 K.P)).card
          ≤ ∑ u ∈ K.L_mix, (gateDirectInputsP6 K.P u).card := Finset.card_biUnion_le
        _ ≤ ∑ _u ∈ K.L_mix, 1 := Finset.sum_le_sum fun u hu => by
            obtain ⟨_, _, _, _, _, _, hLR, _⟩ := K.out_direct.2 u hu
            rcases hLR with ⟨p, q⟩ | ⟨p, q⟩ <;> unfold gateDirectInputsP6 <;> rw [p, q] <;> simp
        _ = K.L_mix.card := by simp
    have hI1L_bi : (K.I_1L.biUnion (gateDirectInputsP6 K.P)).card ≤ K.I_1L.card := by
      calc (K.I_1L.biUnion (gateDirectInputsP6 K.P)).card
          ≤ ∑ v ∈ K.I_1L, (gateDirectInputsP6 K.P v).card := Finset.card_biUnion_le
        _ = ∑ _v ∈ K.I_1L, 1 := Finset.sum_congr rfl fun v hv => (Finset.mem_filter.mp hv).2.1
        _ = K.I_1L.card := by simp
    have hbi_sub : (K.L_mix ∪ K.S_1A ∪ K.I_1L).biUnion (gateDirectInputsP6 K.P) ⊆
        (K.L_mix.biUnion (gateDirectInputsP6 K.P) ∪ K.S_1A.image K.coordOf) ∪ K.I_1L.biUnion (gateDirectInputsP6 K.P) := by
      intro a ha; rcases Finset.mem_biUnion.mp ha with ⟨v, hv, hav⟩
      rcases Finset.mem_union.mp hv with hLS | h1L
      · rcases Finset.mem_union.mp hLS with hL | hS
        · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨v, hL, hav⟩))
        · exact Finset.mem_union_left _ (Finset.mem_union_right _ (hS1A_bi ▸ Finset.mem_biUnion.mpr ⟨v, hS, hav⟩))
      · exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨v, h1L, hav⟩)
    have hbi_le : ((K.L_mix ∪ K.S_1A ∪ K.I_1L).biUnion (gateDirectInputsP6 K.P)).card ≤
        K.L_mix.card + (K.S_1A.image K.coordOf).card + K.I_1L.card := by
      have h0 := Finset.card_le_card hbi_sub
      have h1 := Finset.card_union_le (K.L_mix.biUnion (gateDirectInputsP6 K.P) ∪ K.S_1A.image K.coordOf) (K.I_1L.biUnion (gateDirectInputsP6 K.P))
      have h2 := Finset.card_union_le (K.L_mix.biUnion (gateDirectInputsP6 K.P)) (K.S_1A.image K.coordOf)
      omega
    have hR1_le : (K.S_1A.image K.coordOf).card ≤ K.S_1A.card := Finset.card_image_le
    unfold R_1; omega
  exact ⟨hs256, hI_card, hAout_part, hInon1A_card, hI_decomp, hnl_eq, hc1⟩

private theorem part2_arith_contra_p8 :
    ∀ R1 K1 K2 U : Fin 15,
      R1.val + K1.val + K2.val + U.val ≤ 14 →
      let all_r := R1.val * (R1.val + 1) / 2
      let opp_r := if R1.val = 0 then 0 else ((R1.val + 1) / 2) * ((R1.val + 2) / 2)
      let z4_l00 := if R1.val = 0 then U.val * (U.val - 1) / 2 + K2.val else U.val * (U.val - 1)
      let amm := 2 * R1.val + U.val
      let amn_rem := 2 * R1.val + all_r + opp_r + 4 * U.val + 2 * R1.val * U.val
      (if K2.val = 0 then amm + amn_rem + z4_l00 + K1.val
       else amm + amn_rem + (K1.val + opp_r + 2 * K2.val + 2 * U.val) + z4_l00) < 256 := by
  decide

private theorem part2_ge_783 {s : ℕ} (K : P8Ctx s)
    (hall : ∀ u : Fin s, isAndTypeB2Op (K.P.lines u).op = true) :
    783 ≤ s := by
  by_contra hlt
  have hs_le : s ≤ 782 := by omega
  have hnot_lin : ∀ u : Fin s, isLinearB2Op (K.P.lines u).op ≠ true := fun u hlin => by
    have ha := hall u; unfold isAndTypeB2Op at ha; simp [hlin] at ha
  have hAout_eq : K.A_out = K.O := by
    ext u; simp only [A_out, Finset.mem_filter]; exact ⟨fun h => h.1, fun h => ⟨h, hall u⟩⟩
  have hLmix0 : K.L_mix = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun u hu => hnot_lin u (Finset.mem_filter.mp hu).2.1
  have hFL0 : K.F_L = ∅ := by unfold F_L; rw [hLmix0]; simp
  have hI1L0 : K.I_1L = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun v hv => hnot_lin v (Finset.mem_filter.mp hv).2.2
  have hAMN_0A : K.A_MN_0A = K.A_MN := by
    ext u; simp only [A_MN_0A, Finset.mem_filter]
    refine ⟨fun h => h.1, fun hu => ⟨hu, ?_⟩⟩
    have hz := (Finset.mem_sdiff.mp (K.c5_pnn.2.1 (Finset.mem_image_of_mem K.zMN hu))).1
    rcases Finset.mem_union.mp hz with h1L | h0
    · rw [hI1L0] at h1L; exact absurd h1L (Finset.notMem_empty _)
    · exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp h0).1, (Finset.mem_filter.mp h0).2, hall _⟩
  have hANN_0A : K.A_NN_hi_0A = K.A_NN_hi := by
    ext u; simp only [A_NN_hi_0A, Finset.mem_filter]
    refine ⟨fun h => h.1, fun hu => ⟨hu, ?_⟩⟩
    have hz := (Finset.mem_sdiff.mp (K.c5_pnn.2.2.1 (K.ann_hi_spec hu).2.1)).1
    rcases Finset.mem_union.mp hz with h1L | h0
    · rw [hI1L0] at h1L; exact absurd h1L (Finset.notMem_empty _)
    · exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp h0).1, (Finset.mem_filter.mp h0).2, hall _⟩
  obtain ⟨hs256, hI_card, hAout_card, _, hI_decomp, _, hc1⟩ := K.c1_slack
  have hAout256 : K.A_out.card = 256 := by rw [hAout_eq, K.hO_card]
  have hsum14 : K.R_1 + K.E_iso.card + K.H.card + K.U.card ≤ 14 := by
    rw [hLmix0, hI1L0] at hc1; rw [hFL0] at hI_decomp; simp only [Finset.card_empty] at hc1 hI_decomp; omega
  have hAMM := K.amm_bound
  have hAMN_rem := K.amn_0a_bound
  have hANN_rem := K.ann_0a_bound
  have hZ4L00 := K.z4_l00_bound
  have hAMN_split : K.A_MN.card = (K.A_MN_0A \ K.Z_4).card + K.Z_4.card := by
    rw [← hAMN_0A]; exact (Finset.card_sdiff_add_card_eq_card (Finset.filter_subset _ _)).symm
  have hANN_split : K.A_NN.card = K.E_iso.card + (K.A_NN_hi_0A \ K.L_00).card + K.L_00.card := by
    have hEsub : K.E_iso ⊆ K.A_NN := Finset.filter_subset _ _
    have h1 : K.A_NN_hi.card + K.E_iso.card = K.A_NN.card := Finset.card_sdiff_add_card_eq_card hEsub
    have h2 : (K.A_NN_hi_0A \ K.L_00).card + K.L_00.card = K.A_NN_hi.card := by
      rw [← hANN_0A]; exact Finset.card_sdiff_add_card_eq_card (Finset.filter_subset _ _)
    omega
  have hlt256 := part2_arith_contra_p8
    ⟨K.R_1, by omega⟩ ⟨K.E_iso.card, by omega⟩ ⟨K.H.card, by omega⟩ ⟨K.U.card, by omega⟩ hsum14
  dsimp only at hlt256
  by_cases hH0 : K.H.card = 0
  · have hH_em : K.H = ∅ := Finset.card_eq_zero.mp hH0
    have hhi0 : K.A_NN_hi = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]; intro u hu
      have := (K.ann_hi_spec hu).1; rw [hH_em] at this; exact Finset.notMem_empty _ this
    have hL00_0 : K.L_00.card = 0 := by
      have hsub : K.L_00 ⊆ K.A_NN_hi_0A := Finset.filter_subset _ _
      rw [hANN_0A, hhi0] at hsub; rw [Finset.subset_empty.mp hsub]; simp
    have hrem0 : (K.A_NN_hi_0A \ K.L_00).card = 0 := by rw [hANN_0A, hhi0]; simp
    simp only [hH0, ↓reduceIte] at hlt256
    rw [hH0] at hZ4L00
    omega
  · simp only [hH0, ↓reduceIte] at hlt256
    omega

/-! ### S5. Full-`B_2` Structural Lemmas & `516 ≤ C.size` Siege (Part 3) -/

private def L_pure_bad {s : ℕ} (K : P8Ctx s) : Finset (Fin s) :=
  K.L_pure.filter fun u => K.leftChild u ∈ K.I_2A ∪ K.I_1A ∨ K.rightChild u ∈ K.I_2A ∪ K.I_1A

private theorem lpure_spec {s : ℕ} (K : P8Ctx s) {u : Fin s} (hu : u ∈ K.L_pure) :
    ∃ (j : Fin 256) (c0 : Bool), u = K.gOut j ∧
      (K.P.lines u).left = .gate (K.leftChild u) ∧ (K.P.lines u).right = .gate (K.rightChild u) ∧
      K.leftChild u ≠ K.rightChild u ∧ (K.leftChild u).val < u.val ∧ (K.rightChild u).val < u.val ∧
      ∀ x : ZMod Secp256k1.n, x ≠ 0 →
        K.Cmat.eval (encodeSecpPoint (x • Secp256k1.gen)) j =
          xor c0 (xor (K.P.trace (encodeSecpPoint (x • Secp256k1.gen)) (.gate (K.leftChild u)))
                      (K.P.trace (encodeSecpPoint (x • Secp256k1.gen)) (.gate (K.rightChild u)))) := by
  rcases Finset.mem_filter.mp hu with ⟨huO, hlin, hc0⟩
  rw [K.hO_eq] at huO; rcases Finset.mem_image.mp huO with ⟨j, _, rfl⟩
  obtain ⟨c0, hc0_op⟩ := linear_eq_xor_const hlin
  cases hl : (K.P.lines (K.gOut j)).left with
  | input a =>
      exfalso; have ha : a ∈ gateDirectInputsP6 K.P (K.gOut j) := by unfold gateDirectInputsP6; rw [hl]; simp
      have := Finset.card_pos.mpr ⟨a, ha⟩; omega
  | gate yL => cases hr : (K.P.lines (K.gOut j)).right with
    | input b =>
        exfalso; have hb : b ∈ gateDirectInputsP6 K.P (K.gOut j) := by unfold gateDirectInputsP6; rw [hr]; simp
        have := Finset.card_pos.mpr ⟨b, hb⟩; omega
    | gate yR =>
        have hL : K.leftChild (K.gOut j) = yL := by simp [leftChild, hl]
        have hR : K.rightChild (K.gOut j) = yR := by simp [rightChild, hr]
        have hne : yL ≠ yR := fun h => (K.hnorm (K.gOut j)).1 (by rw [hl, hr, h])
        have hltL := K.P.lines_left_lt (K.gOut j); rw [hl] at hltL
        have hltR := K.P.lines_right_lt (K.gOut j); rw [hr] at hltR
        refine ⟨j, xor (K.neg j) c0, rfl, by rw [hL], by rw [hR], by rwa [hL, hR], by rwa [hL], by rwa [hR], fun x hx => ?_⟩
        have htr := K.htrace_out x hx j
        rw [B2Program.trace_gate, K.P.eval_eq_lines, hl, hr, hc0_op, ← hL, ← hR] at htr
        have h1 := (bool_xor_eq_iff (K.neg j) _ _).mp htr.symm
        rw [h1]
        generalize K.neg j = n; generalize K.P.trace (encodeSecpPoint (x • Secp256k1.gen)) (.gate (K.leftChild (K.gOut j))) = vL
        generalize K.P.trace (encodeSecpPoint (x • Secp256k1.gen)) (.gate (K.rightChild (K.gOut j))) = vR
        cases n <;> cases c0 <;> cases vL <;> cases vR <;> rfl

private theorem fl_spec {s : ℕ} (K : P8Ctx s) {v : Fin s} (hv : v ∈ K.F_L) :
    ∃ (j : Fin 256) (a : Fin 513) (c : Bool),
      K.gOut j ∈ K.L_mix ∧ K.lmixChild (K.gOut j) = v ∧ 1 ≤ a.val ∧ v.val < (K.gOut j).val ∧
      ∀ x : ZMod Secp256k1.n, x ≠ 0 →
        K.Cmat.eval (encodeSecpPoint (x • Secp256k1.gen)) j =
          xor c (xor (K.P.trace (encodeSecpPoint (x • Secp256k1.gen)) (.gate v))
                     (encodeSecpPoint (x • Secp256k1.gen) a)) := by
  rcases Finset.mem_image.mp hv with ⟨u, hu, rfl⟩
  obtain ⟨j, v', a, c, rfl, ha1, hlr, hev⟩ := K.out_direct.2 u hu
  have hv_eq : K.lmixChild (K.gOut j) = v' := by rcases hlr with ⟨p, q⟩ | ⟨p, q⟩ <;> simp [lmixChild, p, q]
  have hlt : v'.val < (K.gOut j).val := by
    rcases hlr with ⟨p, _⟩ | ⟨_, q⟩
    · have h := K.P.lines_left_lt (K.gOut j); rw [p] at h; exact h
    · have h := K.P.lines_right_lt (K.gOut j); rw [q] at h; exact h
  rw [hv_eq]
  exact ⟨j, a, c, hu, hv_eq, ha1, hlt, hev⟩

private theorem full_entropy_cut {s : ℕ} (K : P8Ctx s) :
    256 ≤ K.A_MM.card + 2 * K.A_MN.card + 2 * K.A_NN.card + K.E_iso.card + K.H.card +
      2 * K.F_L.card + K.U.card + K.I_2L.card + K.L_pure_bad.card := by
  let K_cut : Finset (Fin s) := K.A_out ∪ K.L_mix ∪ K.F_L ∪ K.Z_MN ∪ K.P_NN ∪ K.U ∪ K.I_2L ∪ K.L_pure_bad
  let nz : Finset (ZMod Secp256k1.n) := Finset.univ.erase 0
  let f : {x : ZMod Secp256k1.n // x ∈ nz} → (K_cut → Bool) :=
    fun x v => K.P.trace (encodeSecpPoint (x.1 • Secp256k1.gen)) (.gate v.1)
  have hfinj : Function.Injective f := by
    intro x₁ x₂ hfeq; apply Subtype.ext
    have hx₁ : x₁.1 ≠ 0 := Finset.ne_of_mem_erase x₁.2
    have hx₂ : x₂.1 ≠ 0 := Finset.ne_of_mem_erase x₂.2
    set xb₁ := encodeSecpPoint (x₁.1 • Secp256k1.gen)
    set xb₂ := encodeSecpPoint (x₂.1 • Secp256k1.gen)
    have hK : ∀ v ∈ K_cut, K.P.trace xb₁ (.gate v) = K.P.trace xb₂ (.gate v) :=
      fun v hv => congrFun hfeq ⟨v, hv⟩
    have hallO : ∀ (idx : ℕ) (hidx : idx < s), (⟨idx, hidx⟩ : Fin s) ∈ K.O →
        K.P.trace xb₁ (.gate ⟨idx, hidx⟩) = K.P.trace xb₂ (.gate ⟨idx, hidx⟩) := by
      intro idx; induction idx using Nat.strong_induction_on with
      | ind idx ih =>
          intro hidx huO; let u : Fin s := ⟨idx, hidx⟩
          rcases (isEssentialB2Op_iff_linear_or_andType _).mp (K.hnorm u).2 with hlin | hand
          · by_cases hc0 : (gateDirectInputsP6 K.P u).card = 0
            · have huLp : u ∈ K.L_pure := Finset.mem_filter.mpr ⟨huO, hlin, hc0⟩
              by_cases hbad : u ∈ K.L_pure_bad
              · exact hK u (Finset.mem_union_right _ hbad)
              · obtain ⟨_, _, _, hL, hR, _, hltL, hltR, _⟩ := K.lpure_spec huLp
                have hchild : ∀ y : Fin s, y.val < u.val → y ∉ K.I_2A ∪ K.I_1A →
                    K.P.trace xb₁ (.gate y) = K.P.trace xb₂ (.gate y) := fun y hy_lt hy_nA => by
                  rcases K.gate_partition y with hO | h2L | hFL | h2A | hZP | h1A | hU
                  · exact ih y.val hy_lt y.isLt hO
                  · exact hK y (Finset.mem_union_left _ (Finset.mem_union_right _ h2L))
                  · exact hK y (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _ hFL))))))
                  · exact absurd (Finset.mem_union_left _ h2A) hy_nA
                  · rcases Finset.mem_union.mp hZP with hZ | hP
                    · exact hK y (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _ hZ)))))
                    · exact hK y (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _ hP))))
                  · exact absurd (Finset.mem_union_right _ h1A) hy_nA
                  · exact hK y (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _ hU)))
                have hLnA : K.leftChild u ∉ K.I_2A ∪ K.I_1A := fun h => hbad (Finset.mem_filter.mpr ⟨huLp, Or.inl h⟩)
                have hRnA : K.rightChild u ∉ K.I_2A ∪ K.I_1A := fun h => hbad (Finset.mem_filter.mpr ⟨huLp, Or.inr h⟩)
                rw [B2Program.trace_gate, B2Program.trace_gate, K.P.eval_eq_lines, K.P.eval_eq_lines, hL, hR,
                    hchild _ hltL hLnA, hchild _ hltR hRnA]
            · exact hK u (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨huO, hlin, hc0⟩))))))))
          · exact hK u (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨huO, hand⟩))))))))
    have heval_eq : K.Cmat.eval xb₁ = K.Cmat.eval xb₂ := by
      funext j
      have htr := hallO (K.gOut j).val (K.gOut j).isLt (K.hO_eq ▸ Finset.mem_image_of_mem K.gOut (Finset.mem_univ j))
      rw [K.htrace_out x₁.1 hx₁ j, K.htrace_out x₂.1 hx₂ j] at htr; exact bool_xor_inj htr
    have h1 := K.hCmat x₁.1; have h2 := K.hCmat x₂.1
    unfold solvesSecpAtB2 at h1 h2; rw [heval_eq] at h1; exact h1.symm.trans h2
  have hcard_le := Fintype.card_le_of_injective f hfinj
  rw [Fintype.card_coe, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, ZMod.card,
      Fintype.card_fun, Fintype.card_coe, Fintype.card_bool] at hcard_le
  have hcut256 : 256 ≤ K_cut.card := by
    by_contra hlt
    have hpow : 2 ^ K_cut.card ≤ 2 ^ 255 := Nat.pow_le_pow_right (by decide) (by omega)
    have hn_gt : 2 ^ 255 < Secp256k1.n - 1 := by decide
    omega
  have h1 := Finset.card_union_le (K.A_out ∪ K.L_mix ∪ K.F_L ∪ K.Z_MN ∪ K.P_NN ∪ K.U ∪ K.I_2L) K.L_pure_bad
  have h2 := Finset.card_union_le (K.A_out ∪ K.L_mix ∪ K.F_L ∪ K.Z_MN ∪ K.P_NN ∪ K.U) K.I_2L
  have h3 := Finset.card_union_le (K.A_out ∪ K.L_mix ∪ K.F_L ∪ K.Z_MN ∪ K.P_NN) K.U
  have h4 := Finset.card_union_le (K.A_out ∪ K.L_mix ∪ K.F_L ∪ K.Z_MN) K.P_NN
  have h5 := Finset.card_union_le (K.A_out ∪ K.L_mix ∪ K.F_L) K.Z_MN
  have h6 := Finset.card_union_le (K.A_out ∪ K.L_mix) K.F_L
  have h7 := Finset.card_union_le K.A_out K.L_mix
  have hAout := K.c1_slack.2.2.1
  have hFL := K.lmixChild_inj.2
  have hZ := K.c5_pnn.1
  have hP := K.ann_star.1
  dsimp only [K_cut] at hcut256
  omega

private theorem full_lpb_bound {s : ℕ} (K : P8Ctx s) :
    K.L_pure_bad.card ≤ K.R_1 + 2 * K.U.card := by
  let L_pb_11 : Finset (Fin s) := K.L_pure_bad.filter fun u => K.leftChild u ∈ K.S_1A ∧ K.rightChild u ∈ K.S_1A
  let L_pb_U : Finset (Fin s) := K.L_pure_bad \ L_pb_11
  have hsub_card : K.L_pure_bad.card = L_pb_11.card + L_pb_U.card := by
    have h1 := Finset.card_sdiff_add_card_eq_card (Finset.filter_subset (fun u => K.leftChild u ∈ K.S_1A ∧ K.rightChild u ∈ K.S_1A) K.L_pure_bad)
    dsimp only [L_pb_11, L_pb_U]; omega
  -- Helper: any gate in I_2A ∪ I_1A can be forced to a constant by 1 input bit!
  have h1bit : ∀ y : Fin s, y ∈ K.I_2A ∪ K.I_1A →
      ∃ (a : Fin 513) (ca vy : Bool), 1 ≤ a.val ∧ ∀ xb : Fin 513 → Bool, xb a = ca → K.P.trace xb (.gate y) = vy := by
    intro y hy; rcases Finset.mem_union.mp hy with h2A | h1A
    · obtain ⟨a, _, ca, _, maj, ha1, _, _, _, _, _, hca, _⟩ := K.i2a_spec h2A
      exact ⟨a, ca, maj, ha1, hca⟩
    · exact ⟨K.coordOf y, K.cInOf y, K.majOf y, (K.i1a_spec h1A).1, K.i1a_ctrl_in h1A⟩
  -- Helper: classify any u ∈ L_pure_bad!
  have hclassify : ∀ u ∈ K.L_pure_bad,
      (K.leftChild u ∈ K.S_1A ∧ K.rightChild u ∈ K.S_1A ∧
        K.coordOf (K.leftChild u) = K.coordOf (K.rightChild u) ∧
        K.cInOf (K.leftChild u) = !(K.cInOf (K.rightChild u))) ∨
      (K.eUOf u ∈ K.U ∧ K.yUOf u ∈ K.I_2A ∪ K.I_1A) := by
    intro u hu
    rcases Finset.mem_filter.mp hu with ⟨huLp, hchA⟩
    obtain ⟨j, c0, rfl, _, _, hneLR, hltL, hltR, hev⟩ := K.lpure_spec huLp
    have hpair : ∀ (yA yB : Fin s),
        (yA = K.leftChild (K.gOut j) ∧ yB = K.rightChild (K.gOut j) ∨
         yA = K.rightChild (K.gOut j) ∧ yB = K.leftChild (K.gOut j)) →
        yA ∈ K.I_2A ∪ K.I_1A →
        (yA ∈ K.S_1A ∧ yB ∈ K.S_1A ∧ K.coordOf yA = K.coordOf yB ∧ K.cInOf yA = !(K.cInOf yB)) ∨
        yB ∈ K.U := by
      intro yA yB hyAB hyA
      have hevAB : ∀ x : ZMod Secp256k1.n, x ≠ 0 →
          K.Cmat.eval (encodeSecpPoint (x • Secp256k1.gen)) j =
            xor c0 (xor (K.P.trace (encodeSecpPoint (x • Secp256k1.gen)) (.gate yA))
                        (K.P.trace (encodeSecpPoint (x • Secp256k1.gen)) (.gate yB))) := fun x hx => by
        rcases hyAB with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact hev x hx
        · rw [hev x hx]; generalize K.P.trace (encodeSecpPoint (x • Secp256k1.gen)) (.gate (K.leftChild (K.gOut j))) = a
          generalize K.P.trace (encodeSecpPoint (x • Secp256k1.gen)) (.gate (K.rightChild (K.gOut j))) = b
          cases c0 <;> cases a <;> cases b <;> rfl
      have hyB_lt : yB.val < (K.gOut j).val := by rcases hyAB with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> assumption
      obtain ⟨a, ca, vyA, ha1, hfA⟩ := h1bit yA hyA
      rcases K.gate_partition yB with hBO | hB2L | hBFL | hB2A | hBZP | hB1A | hBU
      · exfalso; rw [K.hO_eq] at hBO; rcases Finset.mem_image.mp hBO with ⟨j', _, hBeq⟩
        have hjj' : j ≠ j' := fun h => by rw [h, hBeq] at hyB_lt; exact lt_irrefl _ hyB_lt
        exact out_coord_cannot_force_output_p8 K.Cmat K.hCmat j j' hjj' a ha1 false ca
          (xor c0 (xor vyA (xor (K.neg j') false))) fun x hx hj' hxa => by
            have htr' := K.htrace_out x hx j'; rw [hBeq, hj'] at htr'
            rw [hevAB x hx, hfA _ hxa, htr']
      · exfalso; obtain ⟨b, c, cb, hb1, hc1, _, _, _, hB_ev⟩ := K.i2l_spec hB2L
        let T : Finset (Fin 513) := {a, b, c}
        have hT1 : ∀ d ∈ T, 1 ≤ d.val := fun d hd => by simp only [T, Finset.mem_insert, Finset.mem_singleton] at hd; rcases hd with rfl | rfl | rfl <;> assumption
        have hT4 : T.card ≤ 4 := le_trans (Finset.card_insert_le _ _) (by have := Finset.card_le_two (a := b) (b := c); omega)
        let f : Fin 513 → Bool := fun d => if d = a then ca else false
        exact finset4_513_cannot_force_output_p8 K.Cmat K.hCmat j T hT1 hT4 f
          (xor c0 (xor vyA (xor cb (xor (f b) (f c))))) fun x hx hm => by
            rw [hevAB x hx, hfA _ (by simpa [f] using hm a (by simp [T])), hB_ev, hm b (by simp [T]), hm c (by simp [T])]
      · exfalso; obtain ⟨j', d, cd, hu'L, _, hd1, _, hB_ev⟩ := K.fl_spec hBFL
        have hjj' : j ≠ j' := fun h => by
          have hc0 := (Finset.mem_filter.mp huLp).2.2; have hcne := (Finset.mem_filter.mp hu'L).2.2
          rw [← h] at hcne; exact hcne hc0
        by_cases had : a = d
        · exact out_coord_cannot_force_output_p8 K.Cmat K.hCmat j j' hjj' a ha1 false ca
            (xor c0 (xor vyA (xor cd (xor false ca)))) fun x hx hj' hxa => by
              have hv := hB_ev x hx; rw [hj', ← had, hxa] at hv
              have hyB : K.P.trace (encodeSecpPoint (x • Secp256k1.gen)) (.gate yB) = xor cd (xor false ca) := by
                have hs := xor_solve_p8 hv; rw [hs]; cases cd <;> cases ca <;> decide
              rw [hevAB x hx, hfA _ hxa, hyB]
        · exact out_pair_coord_cannot_force_output_p8 K.Cmat K.hCmat j j' hjj' a d ha1 hd1 had false ca false
            (xor c0 (xor vyA (xor cd (xor false false)))) fun x hx hj' hxa hxd => by
              have hv := hB_ev x hx; rw [hj', hxd] at hv
              have hyB : K.P.trace (encodeSecpPoint (x • Secp256k1.gen)) (.gate yB) = xor cd (xor false false) := by
                have hs := xor_solve_p8 hv; rw [hs]; cases cd <;> decide
              rw [hevAB x hx, hfA _ hxa, hyB]
      · exfalso; obtain ⟨b, c, cb, cc, majB, hb1, hc1, hbc, _, _, _, hcb, hcc⟩ := K.i2a_spec hB2A
        by_cases hab : a = b
        · exact pair_coord_cannot_force_output_p8 K.Cmat K.hCmat j a c ha1 hc1 (by rw [hab]; exact hbc) ca cc (xor c0 (xor vyA majB))
            fun x hx hxa hxc => by rw [hevAB x hx, hfA _ hxa, hcc _ hxc]
        · exact pair_coord_cannot_force_output_p8 K.Cmat K.hCmat j a b ha1 hb1 hab ca cb (xor c0 (xor vyA majB))
            fun x hx hxa hxb => by rw [hevAB x hx, hfA _ hxa, hcb _ hxb]
      · exfalso; obtain ⟨u', j', cy', maj', hu'A, rfl, _, hsp'⟩ := K.pzr_ctrl hBZP
        have hjj' : j ≠ j' := fun h => by
          have ha := (Finset.mem_filter.mp hu'A).2; have hl := (Finset.mem_filter.mp huLp).2.1
          rw [← h] at ha; unfold isAndTypeB2Op at ha; simp [hl] at ha
        exact out_coord_cannot_force_output_p8 K.Cmat K.hCmat j j' hjj' a ha1 (!maj') ca (xor c0 (xor vyA (!cy')))
          fun x hx hj' hxa => by rw [hevAB x hx, hfA _ hxa, (hsp' x hx).2 hj']
      · left
        have hA1A : yA ∈ K.I_1A := by
          rcases Finset.mem_union.mp hyA with hA2A | hA1A
          · exfalso; obtain ⟨b, c, cb, cc, majA, hb1, hc1, hbc, _, _, _, hcb, hcc⟩ := K.i2a_spec hA2A
            by_cases hbb : b = K.coordOf yB
            · exact pair_coord_cannot_force_output_p8 K.Cmat K.hCmat j c (K.coordOf yB) hc1 (K.i1a_spec hB1A).1
                (by rw [← hbb]; exact Ne.symm hbc) cc (K.cInOf yB) (xor c0 (xor majA (K.majOf yB)))
                fun x hx hxc hxb => by rw [hevAB x hx, hcc _ hxc, K.i1a_ctrl_in hB1A _ hxb]
            · exact pair_coord_cannot_force_output_p8 K.Cmat K.hCmat j b (K.coordOf yB) hb1 (K.i1a_spec hB1A).1
                hbb cb (K.cInOf yB) (xor c0 (xor majA (K.majOf yB)))
                fun x hx hxb hxB => by rw [hevAB x hx, hcb _ hxb, K.i1a_ctrl_in hB1A _ hxB]
          · exact hA1A
        have hceq : K.coordOf yA = K.coordOf yB := by
          by_contra hne
          exact pair_coord_cannot_force_output_p8 K.Cmat K.hCmat j (K.coordOf yA) (K.coordOf yB)
            (K.i1a_spec hA1A).1 (K.i1a_spec hB1A).1 hne (K.cInOf yA) (K.cInOf yB) (xor c0 (xor (K.majOf yA) (K.majOf yB)))
            fun x hx h1 h2 => by rw [hevAB x hx, K.i1a_ctrl_in hA1A _ h1, K.i1a_ctrl_in hB1A _ h2]
        have hpeq : K.cInOf yA = !(K.cInOf yB) := by
          apply bool_eq_not_of_ne_p8; intro heq
          exact single_coord_cannot_force_output_p8 K.Cmat K.hCmat j (K.coordOf yA) (K.i1a_spec hA1A).1 (K.cInOf yA)
            (xor c0 (xor (K.majOf yA) (K.majOf yB))) fun x hx h1 => by
              rw [hevAB x hx, K.i1a_ctrl_in hA1A _ h1, K.i1a_ctrl_in hB1A _ (by rw [← hceq, ← heq]; exact h1)]
        have hnotMM : ∀ (y₁ y₂ : Fin s), y₁ ∈ K.I_1A → y₂ ∈ K.I_1A →
            (∀ x : ZMod Secp256k1.n, x ≠ 0 → K.Cmat.eval (encodeSecpPoint (x • Secp256k1.gen)) j =
              xor c0 (xor (K.P.trace (encodeSecpPoint (x • Secp256k1.gen)) (.gate y₁)) (K.P.trace (encodeSecpPoint (x • Secp256k1.gen)) (.gate y₂)))) →
            y₁ ∉ K.R_MM := fun y₁ y₂ _ hy₂ hev12 hR => by
          obtain ⟨_, uM, jM, majM, huM, rfl, hM⟩ := K.lmm_rmm_ctrl (Finset.mem_union_right _ hR)
          have hjjM : j ≠ jM := fun h => by
            have ha := (Finset.mem_filter.mp (Finset.mem_filter.mp huM).1).2; have hl := (Finset.mem_filter.mp huLp).2.1
            rw [← h] at ha; unfold isAndTypeB2Op at ha; simp [hl] at ha
          exact out_coord_cannot_force_output_p8 K.Cmat K.hCmat j jM hjjM (K.coordOf y₂) (K.i1a_spec hy₂).1 (!majM) (K.cInOf y₂)
            (xor c0 (xor (K.majOf y₁) (K.majOf y₂))) fun x hx hmM hx2 => by
              rw [hev12 x hx, (hM x hx).1 hmM, K.i1a_ctrl_in hy₂ _ hx2]
        have hAS : yA ∈ K.S_1A := Finset.mem_sdiff.mpr ⟨hA1A, hnotMM yA yB hA1A hB1A hevAB⟩
        have hBS : yB ∈ K.S_1A := Finset.mem_sdiff.mpr ⟨hB1A, hnotMM yB yA hB1A hA1A fun x hx => by
          rw [hevAB x hx]; generalize K.P.trace (encodeSecpPoint (x • Secp256k1.gen)) (.gate yA) = a1
          generalize K.P.trace (encodeSecpPoint (x • Secp256k1.gen)) (.gate yB) = a2
          cases c0 <;> cases a1 <;> cases a2 <;> rfl⟩
        exact ⟨hAS, hBS, hceq, hpeq⟩
      · exact Or.inr hBU
    rcases hchA with hLA | hRA
    · rcases hpair (K.leftChild (K.gOut j)) (K.rightChild (K.gOut j)) (Or.inl ⟨rfl, rfl⟩) hLA with h11 | hRU
      · exact Or.inl h11
      · right
        have hLnU : K.leftChild (K.gOut j) ∉ K.U := fun hU => by
          have hN := (Finset.mem_sdiff.mp hU).1
          rcases Finset.mem_union.mp hLA with h2A | h1A
          · have c2 := (Finset.mem_filter.mp h2A).2.1
            rcases Finset.mem_union.mp hN with h1L | h0
            · have c1 := (Finset.mem_filter.mp h1L).2.1; omega
            · have c0' := (Finset.mem_filter.mp h0).2; omega
          · have ha := (Finset.mem_filter.mp h1A).2.2; have c1 := (Finset.mem_filter.mp h1A).2.1
            rcases Finset.mem_union.mp hN with h1L | h0
            · unfold isAndTypeB2Op at ha; simp [(Finset.mem_filter.mp h1L).2.2] at ha
            · have c0' := (Finset.mem_filter.mp h0).2; omega
        exact ⟨by simp [eUOf, hLnU, hRU], by simp [yUOf, hLnU, hLA]⟩
    · rcases hpair (K.rightChild (K.gOut j)) (K.leftChild (K.gOut j)) (Or.inr ⟨rfl, rfl⟩) hRA with h11 | hLU
      · exact Or.inl ⟨h11.2.1, h11.1, h11.2.2.1.symm, by rw [h11.2.2.2, Bool.not_not]⟩
      · exact Or.inr ⟨by simp [eUOf, hLU], by simp [yUOf, hLU, hRA]⟩
  -- 1. L_pb_11.card ≤ K.R_1:
  have h11_le : L_pb_11.card ≤ K.R_1 := by
    let rT : Fin s → Fin s := fun u => if K.cInOf (K.leftChild u) = true then K.leftChild u else K.rightChild u
    let rF : Fin s → Fin s := fun u => if K.cInOf (K.leftChild u) = true then K.rightChild u else K.leftChild u
    have hr_spec : ∀ u ∈ L_pb_11, rT u ∈ K.S_1A ∧ rF u ∈ K.S_1A ∧ K.cInOf (rT u) = true ∧ K.cInOf (rF u) = false ∧
        K.coordOf (rT u) = K.coordOf (rF u) := by
      intro u hu; rcases Finset.mem_filter.mp hu with ⟨huB, hLS, hRS⟩
      rcases hclassify u huB with ⟨_, _, hceq, hpeq⟩ | ⟨heU, _⟩
      · dsimp only [rT, rF]; split_ifs with hL
        · have hR : K.cInOf (K.rightChild u) = false := by simpa [hL] using (congrArg Bool.not hpeq).symm
          exact ⟨hLS, hRS, hL, hR, hceq⟩
        · have hLf : K.cInOf (K.leftChild u) = false := Bool.eq_false_iff.mpr hL
          have hRt : K.cInOf (K.rightChild u) = true := by simpa [hLf] using (congrArg Bool.not hpeq).symm
          exact ⟨hRS, hLS, hRt, hLf, hceq.symm⟩
      · exfalso
        have hnotU : ∀ v ∈ K.S_1A, v ∉ K.U := fun v hv hU => by
          have h1A := (Finset.mem_sdiff.mp hv).1; have ha := (Finset.mem_filter.mp h1A).2.2; have c1 := (Finset.mem_filter.mp h1A).2.1
          rcases Finset.mem_union.mp (Finset.mem_sdiff.mp hU).1 with h1L | h0
          · unfold isAndTypeB2Op at ha; simp [(Finset.mem_filter.mp h1L).2.2] at ha
          · have c0' := (Finset.mem_filter.mp h0).2; omega
        dsimp only [eUOf] at heU; split_ifs at heU with hLU
        · exact hnotU _ hLS hLU
        · exact hnotU _ hRS heU
    have hrT_inj : Set.InjOn rT L_pb_11 := by
      intro u₁ hu₁ u₂ hu₂ heq; by_contra hne
      obtain ⟨j₁, c₁, rfl, _, _, _, _, _, hev₁⟩ := K.lpure_spec (Finset.mem_filter.mp (Finset.mem_filter.mp hu₁).1).1
      obtain ⟨j₂, c₂, rfl, _, _, _, _, _, hev₂⟩ := K.lpure_spec (Finset.mem_filter.mp (Finset.mem_filter.mp hu₂).1).1
      have hjne : j₁ ≠ j₂ := fun h => hne (congrArg K.gOut h)
      have h1 := hr_spec (K.gOut j₁) hu₁; have h2 := hr_spec (K.gOut j₂) hu₂
      have hev_rf : ∀ (u : Fin s) (j : Fin 256) (c : Bool), u = K.gOut j →
          (∀ x : ZMod Secp256k1.n, x ≠ 0 → K.Cmat.eval (encodeSecpPoint (x • Secp256k1.gen)) j =
            xor c (xor (K.P.trace (encodeSecpPoint (x • Secp256k1.gen)) (.gate (K.leftChild u))) (K.P.trace (encodeSecpPoint (x • Secp256k1.gen)) (.gate (K.rightChild u))))) →
          ∀ x : ZMod Secp256k1.n, x ≠ 0 → K.Cmat.eval (encodeSecpPoint (x • Secp256k1.gen)) j =
            xor c (xor (K.P.trace (encodeSecpPoint (x • Secp256k1.gen)) (.gate (rT u))) (K.P.trace (encodeSecpPoint (x • Secp256k1.gen)) (.gate (rF u)))) := by
        intro u j c rfl hev x hx; dsimp only [rT, rF]; split_ifs
        · exact hev x hx
        · rw [hev x hx]; generalize K.P.trace (encodeSecpPoint (x • Secp256k1.gen)) (.gate (K.leftChild (K.gOut j))) = a1
          generalize K.P.trace (encodeSecpPoint (x • Secp256k1.gen)) (.gate (K.rightChild (K.gOut j))) = a2
          cases c <;> cases a1 <;> cases a2 <;> rfl
      have h1' := hev_rf (K.gOut j₁) j₁ c₁ rfl hev₁; have h2' := hev_rf (K.gOut j₂) j₂ c₂ rfl hev₂
      have hc12 : K.coordOf (rF (K.gOut j₁)) = K.coordOf (rF (K.gOut j₂)) :=
        h1.2.2.2.2.symm.trans ((congrArg K.coordOf heq).trans h2.2.2.2.2)
      have ha1 : 1 ≤ (K.coordOf (rF (K.gOut j₁))).val := (K.i1a_spec (Finset.mem_sdiff.mp h1.2.1).1).1
      exact out_coord_cannot_force_output_p8 K.Cmat K.hCmat j₁ j₂ hjne (K.coordOf (rF (K.gOut j₁))) ha1 false false
        (xor c₁ (xor (K.majOf (rF (K.gOut j₁))) (xor c₂ (K.majOf (rF (K.gOut j₂)))))) fun x hx hj2 hxa => by
          have hv1 := h1' x hx; have hv2 := h2' x hx; rw [hj2, ← heq] at hv2
          have hrf1 := K.i1a_ctrl_in (Finset.mem_sdiff.mp h1.2.1).1 _ (by rw [h1.2.2.2.1]; exact hxa)
          have hrf2 := K.i1a_ctrl_in (Finset.mem_sdiff.mp h2.2.1).1 _ (by rw [← hc12, h2.2.2.2.1]; exact hxa)
          rw [hrf1] at hv1; rw [hrf2] at hv2
          have hrt := xor_solve_p8 hv2; rw [hv1, hrt]
          generalize K.majOf (rF (K.gOut j₁)) = m1; generalize K.majOf (rF (K.gOut j₂)) = m2
          cases c₁ <;> cases c₂ <;> cases m1 <;> cases m2 <;> decide
    let T_img : Finset (Fin s) := L_pb_11.image rT
    have hT_sub : T_img ⊆ K.S_1A := fun v hv => by rcases Finset.mem_image.mp hv with ⟨u, hu, rfl⟩; exact (hr_spec u hu).1
    have hImg_eq : (K.S_1A \ T_img).image K.coordOf = K.S_1A.image K.coordOf := by
      ext a; simp only [Finset.mem_image]
      constructor
      · rintro ⟨v, hv, rfl⟩; exact ⟨v, (Finset.mem_sdiff.mp hv).1, rfl⟩
      · rintro ⟨v, hv, rfl⟩
        by_cases hvT : v ∈ T_img
        · rcases Finset.mem_image.mp hvT with ⟨u, hu, rfl⟩
          have hrF_nT : rF u ∉ T_img := fun h => by
            rcases Finset.mem_image.mp h with ⟨u', hu', he⟩
            have h1 := (hr_spec u hu).2.2.2.1; have h2 := (hr_spec u' hu').2.2.1
            rw [← he] at h1; rw [h2] at h1; cases h1
          exact ⟨rF u, Finset.mem_sdiff.mpr ⟨(hr_spec u hu).2.1, hrF_nT⟩, (hr_spec u hu).2.2.2.2.symm⟩
        · exact ⟨v, Finset.mem_sdiff.mpr ⟨hv, hvT⟩, rfl⟩
    have hcard_T : T_img.card = L_pb_11.card := Finset.card_image_of_injOn hrT_inj
    have hle1 : (K.S_1A.image K.coordOf).card ≤ (K.S_1A \ T_img).card := by rw [← hImg_eq]; exact Finset.card_image_le
    have hle2 : (K.S_1A \ T_img).card + T_img.card = K.S_1A.card := Finset.card_sdiff_add_card_eq_card hT_sub
    unfold R_1; omega
  -- 2. L_pb_U.card ≤ 2 * K.U.card:
  have hU_props : ∀ u ∈ L_pb_U, K.eUOf u ∈ K.U ∧ K.yUOf u ∈ K.I_2A ∪ K.I_1A := by
    intro u hu; rcases Finset.mem_sdiff.mp hu with ⟨huB, hn11⟩
    rcases hclassify u huB with ⟨hLS, hRS, _, _⟩ | hU
    · exact absurd (Finset.mem_filter.mpr ⟨huB, hLS, hRS⟩) hn11
    · exact hU
  have hU_le : L_pb_U.card ≤ 2 * K.U.card := by
    have hfib2 : ∀ e ∈ K.U, (L_pb_U.filter fun u => K.eUOf u = e).card ≤ 2 := by
      intro e _; by_contra hgt
      obtain ⟨u₁, h1, u₂, h2, u₃, h3, h12, h13, h23⟩ := Finset.two_lt_card.mp (by omega : 2 < (L_pb_U.filter fun u => K.eUOf u = e).card)
      rcases Finset.mem_filter.mp h1 with ⟨h1U, he1⟩; rcases Finset.mem_filter.mp h2 with ⟨h2U, he2⟩; rcases Finset.mem_filter.mp h3 with ⟨h3U, he3⟩
      have hpair_rule : ∀ (ua ub : Fin s), ua ∈ L_pb_U → ub ∈ L_pb_U → ua ≠ ub → K.eUOf ua = e → K.eUOf ub = e →
          K.yUOf ua ∈ K.I_1A ∧ K.yUOf ub ∈ K.I_1A ∧ K.coordOf (K.yUOf ua) = K.coordOf (K.yUOf ub) ∧
          K.cInOf (K.yUOf ua) = !(K.cInOf (K.yUOf ub)) := by
        intro ua ub hua hub hne hea heb
        obtain ⟨ja, ca, rfl, _, _, _, _, _, heva⟩ := K.lpure_spec (Finset.mem_filter.mp (Finset.mem_sdiff.mp hua).1).1
        obtain ⟨jb, cb, rfl, _, _, _, _, _, hevb⟩ := K.lpure_spec (Finset.mem_filter.mp (Finset.mem_sdiff.mp hub).1).1
        have hjne : ja ≠ jb := fun h => hne (congrArg K.gOut h)
        have hev_ey : ∀ (u : Fin s) (j : Fin 256) (c : Bool), u = K.gOut j → K.eUOf u = e →
            (∀ x : ZMod Secp256k1.n, x ≠ 0 → K.Cmat.eval (encodeSecpPoint (x • Secp256k1.gen)) j =
              xor c (xor (K.P.trace (encodeSecpPoint (x • Secp256k1.gen)) (.gate (K.leftChild u))) (K.P.trace (encodeSecpPoint (x • Secp256k1.gen)) (.gate (K.rightChild u))))) →
            ∀ x : ZMod Secp256k1.n, x ≠ 0 → K.Cmat.eval (encodeSecpPoint (x • Secp256k1.gen)) j =
              xor c (xor (K.P.trace (encodeSecpPoint (x • Secp256k1.gen)) (.gate e)) (K.P.trace (encodeSecpPoint (x • Secp256k1.gen)) (.gate (K.yUOf u)))) := by
          intro u j c rfl he hev x hx; rw [← he]; dsimp only [eUOf, yUOf]; split_ifs
          · exact hev x hx
          · rw [hev x hx]; generalize K.P.trace (encodeSecpPoint (x • Secp256k1.gen)) (.gate (K.leftChild (K.gOut j))) = a1
            generalize K.P.trace (encodeSecpPoint (x • Secp256k1.gen)) (.gate (K.rightChild (K.gOut j))) = a2
            cases c <;> cases a1 <;> cases a2 <;> rfl
        have hax := hev_ey (K.gOut ja) ja ca rfl hea heva
        have hbx := hev_ey (K.gOut jb) jb cb rfl heb hevb
        have hkill_2A : ∀ (y₁ y₂ : Fin s) (j₁ j₂ : Fin 256) (c₁ c₂ : Bool), j₁ ≠ j₂ →
            y₁ ∈ K.I_2A → y₂ ∈ K.I_2A ∪ K.I_1A →
            (∀ x : ZMod Secp256k1.n, x ≠ 0 → K.Cmat.eval (encodeSecpPoint (x • Secp256k1.gen)) j₁ =
              xor c₁ (xor (K.P.trace (encodeSecpPoint (x • Secp256k1.gen)) (.gate e)) (K.P.trace (encodeSecpPoint (x • Secp256k1.gen)) (.gate y₁)))) →
            (∀ x : ZMod Secp256k1.n, x ≠ 0 → K.Cmat.eval (encodeSecpPoint (x • Secp256k1.gen)) j₂ =
              xor c₂ (xor (K.P.trace (encodeSecpPoint (x • Secp256k1.gen)) (.gate e)) (K.P.trace (encodeSecpPoint (x • Secp256k1.gen)) (.gate y₂)))) →
            False := by
          intro y₁ y₂ j₁ j₂ c₁ c₂ hne12 hy1_2A hy2_A hv1 hv2
          obtain ⟨a, b, ca1, cb1, maj1, ha1, hb1, hab, _, _, _, hca1, hcb1⟩ := K.i2a_spec hy1_2A
          obtain ⟨d, cd, vy2, hd1, hf2⟩ := h1bit y₂ hy2_A
          have hpick : ∃ (p : Fin 513) (cp : Bool), 1 ≤ p.val ∧ p ≠ d ∧ ∀ xb : Fin 513 → Bool, xb p = cp → K.P.trace xb (.gate y₁) = maj1 := by
            by_cases hda : a = d
            · exact ⟨b, cb1, hb1, by rw [← hda]; exact Ne.symm hab, hcb1⟩
            · exact ⟨a, ca1, ha1, hda, hca1⟩
          obtain ⟨p, cp, hp1, hpd, hfp⟩ := hpick
          exact out_pair_coord_cannot_force_output_p8 K.Cmat K.hCmat j₁ j₂ hne12 p d hp1 hd1 hpd false cp cd
            (xor c₁ (xor maj1 (xor c₂ vy2))) fun x hx hj2 hxp hxd => by
              have e1 := hv1 x hx; have e2 := hv2 x hx; rw [hj2, hf2 _ hxd] at e2; rw [hfp _ hxp] at e1
              have hev_e := xor_solve_p8 e2; rw [e1, hev_e]
              cases c₁ <;> cases c₂ <;> cases maj1 <;> cases vy2 <;> decide
        have hyA1A : K.yUOf (K.gOut ja) ∈ K.I_1A := by
          rcases Finset.mem_union.mp (hU_props (K.gOut ja) hua).2 with h2A | h1A
          · exact absurd (hkill_2A _ _ ja jb ca cb hjne h2A (hU_props (K.gOut jb) hub).2 hax hbx) False.elim
          · exact h1A
        have hyB1A : K.yUOf (K.gOut jb) ∈ K.I_1A := by
          rcases Finset.mem_union.mp (hU_props (K.gOut jb) hub).2 with h2A | h1A
          · exact absurd (hkill_2A _ _ jb ja cb ca (Ne.symm hjne) h2A (hU_props (K.gOut ja) hua).2 hbx hax) False.elim
          · exact h1A
        have hceq : K.coordOf (K.yUOf (K.gOut ja)) = K.coordOf (K.yUOf (K.gOut jb)) := by
          by_contra hne_c
          exact out_pair_coord_cannot_force_output_p8 K.Cmat K.hCmat ja jb hjne
            (K.coordOf (K.yUOf (K.gOut ja))) (K.coordOf (K.yUOf (K.gOut jb))) (K.i1a_spec hyA1A).1 (K.i1a_spec hyB1A).1 hne_c
            false (K.cInOf (K.yUOf (K.gOut ja))) (K.cInOf (K.yUOf (K.gOut jb)))
            (xor ca (xor (K.majOf (K.yUOf (K.gOut ja))) (xor cb (K.majOf (K.yUOf (K.gOut jb)))))) fun x hx hjb hxa hxb => by
              have e1 := hax x hx; have e2 := hbx x hx; rw [hjb, K.i1a_ctrl_in hyB1A _ hxb] at e2; rw [K.i1a_ctrl_in hyA1A _ hxa] at e1
              have hev_e := xor_solve_p8 e2; rw [e1, hev_e]
              generalize K.majOf (K.yUOf (K.gOut ja)) = m1; generalize K.majOf (K.yUOf (K.gOut jb)) = m2
              cases ca <;> cases cb <;> cases m1 <;> cases m2 <;> decide
        have hpeq : K.cInOf (K.yUOf (K.gOut ja)) = !(K.cInOf (K.yUOf (K.gOut jb))) := by
          apply bool_eq_not_of_ne_p8; intro heq
          exact out_coord_cannot_force_output_p8 K.Cmat K.hCmat ja jb hjne
            (K.coordOf (K.yUOf (K.gOut ja))) (K.i1a_spec hyA1A).1 false (K.cInOf (K.yUOf (K.gOut ja)))
            (xor ca (xor (K.majOf (K.yUOf (K.gOut ja))) (xor cb (K.majOf (K.yUOf (K.gOut jb)))))) fun x hx hjb hxa => by
              have e1 := hax x hx; have e2 := hbx x hx
              rw [hjb, K.i1a_ctrl_in hyB1A _ (by rw [← hceq, ← heq]; exact hxa)] at e2
              rw [K.i1a_ctrl_in hyA1A _ hxa] at e1
              have hev_e := xor_solve_p8 e2; rw [e1, hev_e]
              generalize K.majOf (K.yUOf (K.gOut ja)) = m1; generalize K.majOf (K.yUOf (K.gOut jb)) = m2
              cases ca <;> cases cb <;> cases m1 <;> cases m2 <;> decide
        exact ⟨hyA1A, hyB1A, hceq, hpeq⟩
      have hp12 := (hpair_rule u₁ u₂ h1U h2U h12 he1 he2).2.2.2
      have hp13 := (hpair_rule u₁ u₃ h1U h3U h13 he1 he3).2.2.2
      have hp23 := (hpair_rule u₂ u₃ h2U h3U h23 he2 he3).2.2.2
      cases c1 : K.cInOf (K.yUOf u₁) <;> cases c2 : K.cInOf (K.yUOf u₂) <;> cases c3 : K.cInOf (K.yUOf u₃) <;>
        rw [c1, c2] at hp12 <;> rw [c1, c3] at hp13 <;> rw [c2, c3] at hp23 <;>
        first | exact Bool.noConfusion hp12 | exact Bool.noConfusion hp13 | exact Bool.noConfusion hp23
    exact card_le_mul_of_fiber_le_p8 L_pb_U K.U K.eUOf 2 (fun u hu => (hU_props u hu).1) hfib2
  omega

private theorem full_amn_1l_bound {s : ℕ} (K : P8Ctx s) :
    (K.A_MN.filter fun u => K.zMN u ∈ K.I_1L).card ≤ K.U.card + 2 * K.R_1 := by
  let A_1L : Finset (Fin s) := K.A_MN.filter fun u => K.zMN u ∈ K.I_1L
  let y1L : Fin s → Fin s := fun z =>
    match (K.P.lines z).left, (K.P.lines z).right with
    | .input _, .gate y => y | .gate y, .input _ => y | _, _ => z
  have hy1L_spec : ∀ z ∈ K.I_1L, ∃ (b : Fin 513) (c0 : Bool), 1 ≤ b.val ∧ (y1L z).val < z.val ∧
      ∀ xb : Fin 513 → Bool, K.P.trace xb (.gate z) = xor c0 (xor (K.P.trace xb (.gate (y1L z))) (xb b)) := by
    intro z hz; obtain ⟨b, y, c0, hb1, hlt, hlr, hev⟩ := K.i1l_spec hz
    have hy : y1L z = y := by rcases hlr with ⟨p, q⟩ | ⟨p, q⟩ <;> simp [y1L, p, q]
    rw [hy]; exact ⟨b, c0, hb1, hlt, hev⟩
  have hclassify : ∀ u ∈ A_1L,
      y1L (K.zMN u) ∈ K.U ∨
      (y1L (K.zMN u) ∈ K.S_opp_coll ∧ K.coordOf (y1L (K.zMN u)) = K.coordOf (K.mMN u) ∧
        K.cInOf (y1L (K.zMN u)) = !(K.cInOf (K.mMN u))) := by
    intro u hu; rcases Finset.mem_filter.mp hu with ⟨huMN, hz1L⟩
    obtain ⟨hmS, _, j, cz, majOut, rfl, hamn⟩ := K.amn_spec huMN
    have hm1A := (Finset.mem_sdiff.mp hmS).1
    obtain ⟨b, c0, hb1, hlt_yz, hz_ev⟩ := hy1L_spec _ hz1L
    set y := y1L (K.zMN (K.gOut j))
    have hlt_zu : (K.zMN (K.gOut j)).val < (K.gOut j).val := by
      have hA := (Finset.mem_filter.mp huMN).1; obtain ⟨hL, hR, _⟩ := K.aout_children_gates _ hA
      have hltL := K.P.lines_left_lt (K.gOut j); rw [hL] at hltL
      have hltR := K.P.lines_right_lt (K.gOut j); rw [hR] at hltR
      dsimp only [zMN]; split_ifs <;> assumption
    rcases K.gate_partition y with hyO | hy2L | hyFL | hy2A | hyZP | hy1A | hyU
    · exfalso; rw [K.hO_eq] at hyO; rcases Finset.mem_image.mp hyO with ⟨j', _, hyeq⟩
      have hjj' : j ≠ j' := fun h => by
        have h1 : y = K.gOut j := hyeq.symm.trans (congrArg K.gOut h.symm)
        rw [h1] at hlt_yz; omega
      exact out_coord_cannot_force_output_p8 K.Cmat K.hCmat j j' hjj' b hb1 false (xor c0 (xor cz (xor (K.neg j') false))) majOut
        fun x hx hj' hxb => (hamn x hx).1 (by
          have htr' := K.htrace_out x hx j'; rw [hyeq, hj'] at htr'
          rw [hz_ev, htr', hxb]; cases c0 <;> cases cz <;> cases K.neg j' <;> decide)
    · exfalso; obtain ⟨c, d, cd, hc1, hd1, hcd, _, _, hy_ev⟩ := K.i2l_spec hy2L
      let T : Finset (Fin 513) := {b, c, d}
      have hT1 : ∀ a ∈ T, 1 ≤ a.val := fun a ha => by simp only [T, Finset.mem_insert, Finset.mem_singleton] at ha; rcases ha with rfl | rfl | rfl <;> assumption
      have hT4 : T.card ≤ 4 := le_trans (Finset.card_insert_le _ _) (by have := Finset.card_le_two (a := c) (b := d); omega)
      have hex_f : ∃ f : Fin 513 → Bool, xor c0 (xor (xor cd (xor (f c) (f d))) (f b)) = cz := by
        by_cases hbc : b = c
        · refine ⟨fun a => if a = d then xor c0 (xor cd cz) else false, ?_⟩
          simp only [hbc, hcd, ↓reduceIte]; cases c0 <;> cases cd <;> cases cz <;> decide
        · by_cases hbd : b = d
          · refine ⟨fun a => if a = c then xor c0 (xor cd cz) else false, ?_⟩
            simp only [hbd, Ne.symm hcd, ↓reduceIte]; cases c0 <;> cases cd <;> cases cz <;> decide
          · refine ⟨fun a => if a = b then xor c0 (xor cd cz) else false, ?_⟩
            simp only [Ne.symm hbc, Ne.symm hbd, ↓reduceIte]; cases c0 <;> cases cd <;> cases cz <;> decide
      obtain ⟨f, hf⟩ := hex_f
      exact finset4_513_cannot_force_output_p8 K.Cmat K.hCmat j T hT1 hT4 f majOut fun x hx hm =>
        (hamn x hx).1 (by rw [hz_ev, hy_ev, hm c (by simp [T]), hm d (by simp [T]), hm b (by simp [T]), hf])
    · exfalso; obtain ⟨j', d, cd, hu'L, _, hd1, _, hy_ev⟩ := K.fl_spec hyFL
      have hjj' : j ≠ j' := fun h => by
        have ha := (Finset.mem_filter.mp (Finset.mem_filter.mp huMN).1).2; have hl := (Finset.mem_filter.mp hu'L).2.1
        rw [← h] at hl; unfold isAndTypeB2Op at ha; simp [hl] at ha
      by_cases hbd : b = d
      · obtain ⟨k, hlo, hhi, hkj, hkj'⟩ := all4_output_pair_p8 j j' hjj' (!majOut) (xor cd (xor c0 cz))
        have hne0 := zmod_ne_zero_of_unique_range_p8 hlo hhi
        have hvy := hy_ev _ hne0; rw [exact_b2_eval_at_unique_p8 K.Cmat K.hCmat hlo hhi j', hkj'] at hvy
        have htr_y := xor_solve_p8 hvy
        have hzv : K.P.trace (encodeSecpPoint ((k : ZMod Secp256k1.n) • Secp256k1.gen)) (.gate (K.zMN (K.gOut j))) = cz := by
          rw [hz_ev, htr_y, hbd]; generalize encodeSecpPoint ((k : ZMod Secp256k1.n) • Secp256k1.gen) d = xd
          cases c0 <;> cases cd <;> cases cz <;> cases xd <;> decide
        have hf := (hamn _ hne0).1 hzv
        rw [exact_b2_eval_at_unique_p8 K.Cmat K.hCmat hlo hhi j, hkj] at hf; cases majOut <;> cases hf
      · exact out_pair_coord_cannot_force_output_p8 K.Cmat K.hCmat j j' hjj' b d hb1 hd1 hbd (xor cd (xor c0 cz)) false false majOut
          fun x hx hj' hxb hxd => (hamn x hx).1 (by
            have hvy := hy_ev x hx; rw [hj', hxd] at hvy; have htr_y := xor_solve_p8 hvy
            rw [hz_ev, htr_y, hxb]; cases c0 <;> cases cd <;> cases cz <;> decide)
    · exfalso; obtain ⟨c, d, cc, cd, majy, hc1, hd1, hcd, _, _, _, hcc, hcd_c⟩ := K.i2a_spec hy2A
      by_cases hbc : b = c
      · exact pair_coord_cannot_force_output_p8 K.Cmat K.hCmat j b d hb1 hd1 (by rw [hbc]; exact hcd) (xor c0 (xor cz majy)) cd majOut
          fun x hx hxb hxd => (hamn x hx).1 (by rw [hz_ev, hcd_c _ hxd, hxb]; cases c0 <;> cases cz <;> cases majy <;> decide)
      · exact pair_coord_cannot_force_output_p8 K.Cmat K.hCmat j b c hb1 hc1 hbc (xor c0 (xor cz majy)) cc majOut
          fun x hx hxb hxc => (hamn x hx).1 (by rw [hz_ev, hcc _ hxc, hxb]; cases c0 <;> cases cz <;> cases majy <;> decide)
    · exfalso; obtain ⟨u', j', cy', maj', _, rfl, hread', hsp'⟩ := K.pzr_ctrl hyZP
      have hjj' : j ≠ j' := by
        rintro rfl
        have hy_ni : y ∉ K.I_1A := by
          have hN : y ∈ K.I_non1A := by
            rcases Finset.mem_union.mp hyZP with hZ | hP
            · exact (Finset.mem_sdiff.mp (K.c5_pnn.2.1 hZ)).1
            · exact (Finset.mem_sdiff.mp (K.c5_pnn.2.2.1 hP)).1
          intro h1A; rcases Finset.mem_union.mp hN with h1L | h0
          · have ha := (Finset.mem_filter.mp h1A).2.2; unfold isAndTypeB2Op at ha; simp [(Finset.mem_filter.mp h1L).2.2] at ha
          · have h1 := (Finset.mem_filter.mp h1A).2.1; have h0' := (Finset.mem_filter.mp h0).2; omega
        rcases (Finset.mem_filter.mp huMN).2 with ⟨hL, _⟩ | ⟨hL, hR⟩
        · rcases hread' with h | h
          · exact hy_ni (h ▸ hL)
          · have hz : K.zMN (K.gOut j) = y := by dsimp only [zMN]; split_ifs; exact h
            rw [hz] at hlt_yz; exact lt_irrefl _ hlt_yz
        · rcases hread' with h | h
          · have hz : K.zMN (K.gOut j) = y := by dsimp only [zMN]; split_ifs; exact h
            rw [hz] at hlt_yz; exact lt_irrefl _ hlt_yz
          · exact hy_ni (h ▸ hR)
      exact out_coord_cannot_force_output_p8 K.Cmat K.hCmat j j' hjj' b hb1 (!maj') (xor c0 (xor cz (!cy'))) majOut
        fun x hx hj' hxb => (hamn x hx).1 (by rw [hz_ev, (hsp' x hx).2 hj', hxb]; cases c0 <;> cases cz <;> cases cy' <;> decide)
    · right
      have hby : b = K.coordOf y := by
        by_contra hne
        exact pair_coord_cannot_force_output_p8 K.Cmat K.hCmat j b (K.coordOf y) hb1 (K.i1a_spec hy1A).1 hne
          (xor c0 (xor cz (K.majOf y))) (K.cInOf y) majOut fun x hx hxb hxy =>
            (hamn x hx).1 (by rw [hz_ev, K.i1a_ctrl_in hy1A _ hxy, hxb]; cases c0 <;> cases cz <;> cases K.majOf y <;> decide)
      have hz_ncz : xor c0 (xor (K.majOf y) (K.cInOf y)) = !cz := by
        apply bool_eq_not_of_ne_p8; intro heq
        exact single_coord_cannot_force_output_p8 K.Cmat K.hCmat j (K.coordOf y) (K.i1a_spec hy1A).1 (K.cInOf y) majOut
          fun x hx hxy => (hamn x hx).1 (by rw [hz_ev, K.i1a_ctrl_in hy1A _ hxy, hby, hxy, heq])
      have hcm : K.coordOf y = K.coordOf (K.mMN (K.gOut j)) := by
        by_contra hne
        exact pair_coord_cannot_force_output_p8 K.Cmat K.hCmat j (K.coordOf y) (K.coordOf (K.mMN (K.gOut j)))
          (K.i1a_spec hy1A).1 (K.i1a_spec hm1A).1 hne (K.cInOf y) (K.cInOf (K.mMN (K.gOut j))) (!majOut) fun x hx hxy hxm =>
            (hamn x hx).2.2.1 hxm (by rw [hz_ev, K.i1a_ctrl_in hy1A _ hxy, hby, hxy, hz_ncz])
      have hpm : K.cInOf y = !(K.cInOf (K.mMN (K.gOut j))) := by
        apply bool_eq_not_of_ne_p8; intro heq
        exact single_coord_cannot_force_output_p8 K.Cmat K.hCmat j (K.coordOf y) (K.i1a_spec hy1A).1 (K.cInOf y) (!majOut)
          fun x hx hxy => (hamn x hx).2.2.1 (by rw [← hcm, ← heq]; exact hxy) (by rw [hz_ev, K.i1a_ctrl_in hy1A _ hxy, hby, hxy, hz_ncz])
      have hyS : y ∈ K.S_1A := Finset.mem_sdiff.mpr ⟨hy1A, fun hR => by
        obtain ⟨_, uM, jM, majM, huM, rfl, hM⟩ := K.lmm_rmm_ctrl (Finset.mem_union_right _ hR)
        have hjjM : j ≠ jM := fun h => by
          rw [← h] at huM; have hMM := (Finset.mem_filter.mp huM).2
          rcases (Finset.mem_filter.mp huMN).2 with ⟨_, hRn⟩ | ⟨hLn, _⟩ <;> [exact hRn hMM.2; exact hLn hMM.1]
        exact out_coord_cannot_force_output_p8 K.Cmat K.hCmat j jM hjjM (K.coordOf y) (K.i1a_spec hy1A).1 (!majM) (!(K.cInOf y)) majOut
          fun x hx hmM hxy => (hamn x hx).1 (by
            rw [hz_ev, (hM x hx).1 hmM, hby, hxy]
            generalize K.majOf y = my at hz_ncz ⊢; generalize K.cInOf y = cy at hz_ncz ⊢
            cases c0 <;> cases my <;> cases cy <;> cases cz <;> first | rfl | cases hz_ncz)⟩
      have hy_opp : y ∈ K.S_opp_coll := Finset.mem_filter.mpr ⟨hyS, K.mMN (K.gOut j), hmS, hcm.symm, by rw [hpm, Bool.not_not]⟩
      exact ⟨hy_opp, hcm, hpm⟩
    · exact Or.inl hyU
  let A_1L_U := A_1L.filter fun u => y1L (K.zMN u) ∈ K.U
  let A_1L_S := A_1L \ A_1L_U
  have hsplit : A_1L.card = A_1L_U.card + A_1L_S.card := by
    have h1 : A_1L_S.card + A_1L_U.card = A_1L.card :=
      Finset.card_sdiff_add_card_eq_card (Finset.filter_subset (fun u => y1L (K.zMN u) ∈ K.U) A_1L)
    omega
  -- 1. A_1L_U.card ≤ K.U.card:
  have hU_le : A_1L_U.card ≤ K.U.card := by
    refine Finset.card_le_card_of_injOn (fun u => y1L (K.zMN u)) (fun u hu => (Finset.mem_filter.mp hu).2) ?_
    intro u₁ hu₁ u₂ hu₂ heq; by_contra hne
    dsimp only at heq
    have h1 := (Finset.mem_filter.mp hu₁).1; have h2 := (Finset.mem_filter.mp hu₂).1
    obtain ⟨_, _, j₁, cz₁, maj₁, rfl, hamn₁⟩ := K.amn_spec (Finset.mem_filter.mp h1).1
    obtain ⟨hmS₂, _, j₂, cz₂, maj₂, rfl, hamn₂⟩ := K.amn_spec (Finset.mem_filter.mp h2).1
    have hjne : j₁ ≠ j₂ := fun h => hne (congrArg K.gOut h)
    obtain ⟨b₁, c₁, hb1, _, hz1_ev⟩ := hy1L_spec _ (Finset.mem_filter.mp h1).2
    obtain ⟨b₂, c₂, hb2, _, hz2_ev⟩ := hy1L_spec _ (Finset.mem_filter.mp h2).2
    by_cases hb12 : b₁ = b₂
    · by_cases hpol : xor c₁ (xor c₂ (!cz₁)) = cz₂
      · obtain ⟨k, hlo, hhi, hk1, hk2⟩ := all4_output_pair_p8 j₁ j₂ hjne (!maj₁) (!maj₂)
        have hne0 := zmod_ne_zero_of_unique_range_p8 hlo hhi
        have hz1v := (hamn₁ _ hne0).2.1 (by rw [exact_b2_eval_at_unique_p8 K.Cmat K.hCmat hlo hhi j₁, hk1])
        rw [hz1_ev] at hz1v; have hy1 := xor_solve_p8 hz1v.symm
        have hz2v : K.P.trace (encodeSecpPoint ((k : ZMod Secp256k1.n) • Secp256k1.gen)) (.gate (K.zMN (K.gOut j₂))) = cz₂ := by
          rw [hz2_ev, ← heq, hy1, hb12]
          generalize encodeSecpPoint ((k : ZMod Secp256k1.n) • Secp256k1.gen) b₂ = xb
          cases c₁ <;> cases c₂ <;> cases cz₁ <;> cases cz₂ <;> cases xb <;> first | rfl | cases hpol
        have hf := (hamn₂ _ hne0).1 hz2v
        rw [exact_b2_eval_at_unique_p8 K.Cmat K.hCmat hlo hhi j₂, hk2] at hf; cases maj₂ <;> cases hf
      · have hpol' : xor c₁ (xor c₂ (!cz₁)) = !cz₂ := bool_eq_not_of_ne_p8 hpol
        have hm2_1A := (Finset.mem_sdiff.mp hmS₂).1
        exact out_coord_cannot_force_output_p8 K.Cmat K.hCmat j₂ j₁ (Ne.symm hjne) (K.coordOf (K.mMN (K.gOut j₂))) (K.i1a_spec hm2_1A).1
          (!maj₁) (K.cInOf (K.mMN (K.gOut j₂))) (!maj₂) fun x hx hm1 hxm => (hamn₂ x hx).2.2.1 hxm (by
            have hz1v := (hamn₁ x hx).2.1 hm1; rw [hz1_ev] at hz1v; have hy1 := xor_solve_p8 hz1v.symm
            rw [hz2_ev, ← heq, hy1, hb12]
            generalize encodeSecpPoint (x • Secp256k1.gen) b₂ = xb
            cases c₁ <;> cases c₂ <;> cases cz₁ <;> cases cz₂ <;> cases xb <;> first | rfl | cases hpol')
    · exact out_pair_coord_cannot_force_output_p8 K.Cmat K.hCmat j₂ j₁ (Ne.symm hjne) b₁ b₂ hb1 hb2 hb12
        (!maj₁) false (xor c₁ (xor c₂ (xor (!cz₁) cz₂))) maj₂ fun x hx hm1 hx1 hx2 => (hamn₂ x hx).1 (by
          have hz1v := (hamn₁ x hx).2.1 hm1; rw [hz1_ev, hx1] at hz1v; have hy1 := xor_solve_p8 hz1v.symm
          rw [hz2_ev, ← heq, hy1, hx2]; cases c₁ <;> cases c₂ <;> cases cz₁ <;> cases cz₂ <;> decide)
  -- 2. A_1L_S.card ≤ K.S_opp_coll.card ≤ 2 * K.R_1:
  have hS_le : A_1L_S.card ≤ K.S_opp_coll.card := by
    have hS_spec : ∀ u ∈ A_1L_S, y1L (K.zMN u) ∈ K.S_opp_coll ∧
        K.coordOf (y1L (K.zMN u)) = K.coordOf (K.mMN u) ∧ K.cInOf (y1L (K.zMN u)) = !(K.cInOf (K.mMN u)) := fun u hu => by
      rcases Finset.mem_sdiff.mp hu with ⟨hu1L, hnU⟩
      rcases hclassify u hu1L with hU | hS
      · exact absurd (Finset.mem_filter.mpr ⟨hu1L, hU⟩) hnU
      · exact hS
    refine Finset.card_le_card_of_injOn (fun u => y1L (K.zMN u)) (fun u hu => (hS_spec u hu).1) ?_
    intro u₁ hu₁ u₂ hu₂ heq; by_contra hne
    dsimp only at heq
    have h1 := (Finset.mem_sdiff.mp hu₁).1; have h2 := (Finset.mem_sdiff.mp hu₂).1
    obtain ⟨_, _, j₁, cz₁, maj₁, rfl, hamn₁⟩ := K.amn_spec (Finset.mem_filter.mp h1).1
    obtain ⟨hmS₂, _, j₂, cz₂, maj₂, rfl, hamn₂⟩ := K.amn_spec (Finset.mem_filter.mp h2).1
    have hjne : j₁ ≠ j₂ := fun h => hne (congrArg K.gOut h)
    obtain ⟨b₁, c₁, hb1, _, hz1_ev⟩ := hy1L_spec _ (Finset.mem_filter.mp h1).2
    obtain ⟨b₂, c₂, hb2, _, hz2_ev⟩ := hy1L_spec _ (Finset.mem_filter.mp h2).2
    set y := y1L (K.zMN (K.gOut j₁))
    have hy1A : y ∈ K.I_1A := (Finset.mem_sdiff.mp (Finset.mem_filter.mp (hS_spec (K.gOut j₁) hu₁).1).1).1
    have hb_eq : ∀ (u : Fin s) (j : Fin 256) (cz maj : Bool) (b : Fin 513) (c : Bool),
        u = K.gOut j → y1L (K.zMN u) = y → 1 ≤ b.val →
        (∀ x : ZMod Secp256k1.n, x ≠ 0 → K.P.trace (encodeSecpPoint (x • Secp256k1.gen)) (.gate (K.zMN u)) = cz →
          K.Cmat.eval (encodeSecpPoint (x • Secp256k1.gen)) j = maj) →
        (∀ xb : Fin 513 → Bool, K.P.trace xb (.gate (K.zMN u)) = xor c (xor (K.P.trace xb (.gate y)) (xb b))) →
        b = K.coordOf y ∧ xor c (xor (K.majOf y) (K.cInOf y)) = !cz := by
      intro u j cz maj b c rfl _ hb1' hctrl hevz
      have hby : b = K.coordOf y := by
        by_contra hne_b
        exact pair_coord_cannot_force_output_p8 K.Cmat K.hCmat j b (K.coordOf y) hb1' (K.i1a_spec hy1A).1 hne_b
          (xor c (xor cz (K.majOf y))) (K.cInOf y) maj fun x hx hxb hxy =>
            hctrl x hx (by rw [hevz, K.i1a_ctrl_in hy1A _ hxy, hxb]; cases c <;> cases cz <;> cases K.majOf y <;> decide)
      refine ⟨hby, bool_eq_not_of_ne_p8 fun hce => ?_⟩
      exact single_coord_cannot_force_output_p8 K.Cmat K.hCmat j (K.coordOf y) (K.i1a_spec hy1A).1 (K.cInOf y) maj
        fun x hx hxy => hctrl x hx (by rw [hevz, K.i1a_ctrl_in hy1A _ hxy, hby, hxy, hce])
    obtain ⟨hb1y, hp1⟩ := hb_eq (K.gOut j₁) j₁ cz₁ maj₁ b₁ c₁ rfl rfl hb1 (fun x hx => (hamn₁ x hx).1) hz1_ev
    obtain ⟨hb2y, hp2⟩ := hb_eq (K.gOut j₂) j₂ cz₂ maj₂ b₂ c₂ rfl heq.symm hb2 (fun x hx => (hamn₂ x hx).1) (fun xb => by rw [hz2_ev, ← heq])
    have hm2_sp := hS_spec (K.gOut j₂) hu₂; rw [← heq] at hm2_sp
    have hcm2 : K.coordOf (K.mMN (K.gOut j₂)) = K.coordOf y := hm2_sp.2.1.symm
    have hpm2 : K.cInOf (K.mMN (K.gOut j₂)) = !(K.cInOf y) := by rw [hm2_sp.2.2, Bool.not_not]
    exact out_coord_cannot_force_output_p8 K.Cmat K.hCmat j₂ j₁ (Ne.symm hjne) (K.coordOf y) (K.i1a_spec hy1A).1
      (!maj₁) (!(K.cInOf y)) (!maj₂) fun x hx hm1 hxy =>
        (hamn₂ x hx).2.2.1 (by rw [hcm2, hpm2]; exact hxy) (by
          have hz1v := (hamn₁ x hx).2.1 hm1
          rw [hz1_ev, hb1y] at hz1v
          rw [hz2_ev, ← heq, hb2y]
          generalize K.P.trace (encodeSecpPoint (x • Secp256k1.gen)) (.gate y) = vy at hz1v ⊢
          generalize encodeSecpPoint (x • Secp256k1.gen) (K.coordOf y) = xv at hz1v ⊢
          generalize K.majOf y = my at hp1 hp2; generalize K.cInOf y = cy at hp1 hp2
          have hvy : xor vy xv = xor my cy := bool_xor_inj (hz1v.trans hp1.symm)
          rw [hvy, hp2])
  have hsc := K.s_coll_bounds.2.1
  change A_1L.card ≤ _
  omega

private theorem full_ann_hi_1l_bound {s : ℕ} (K : P8Ctx s) :
    (K.A_NN_hi.filter fun u => K.leafNN u ∈ K.I_1L).card ≤ K.U.card := by
  let L_1L : Finset (Fin s) := K.A_NN_hi.filter fun u => K.leafNN u ∈ K.I_1L
  let y1L : Fin s → Fin s := fun z =>
    match (K.P.lines z).left, (K.P.lines z).right with
    | .input _, .gate y => y | .gate y, .input _ => y | _, _ => z
  have hy1L_spec : ∀ z ∈ K.I_1L, ∃ (b : Fin 513) (c0 : Bool), 1 ≤ b.val ∧ (y1L z).val < z.val ∧
      ∀ xb : Fin 513 → Bool, K.P.trace xb (.gate z) = xor c0 (xor (K.P.trace xb (.gate (y1L z))) (xb b)) := by
    intro z hz; obtain ⟨b, y, c0, hb1, hlt, hlr, hev⟩ := K.i1l_spec hz
    have hy : y1L z = y := by rcases hlr with ⟨p, q⟩ | ⟨p, q⟩ <;> simp [y1L, p, q]
    rw [hy]; exact ⟨b, c0, hb1, hlt, hev⟩
  have hmemU : ∀ u ∈ L_1L, y1L (K.leafNN u) ∈ K.U := by
    intro u hu; rcases Finset.mem_filter.mp hu with ⟨huhi, hz1L⟩
    obtain ⟨j, _, cz, rfl, hpair, hsib, ⟨us, hus, hus_ne, hus_rd⟩⟩ := K.ann_hi_canon huhi
    obtain ⟨js, rfl, hjsj, hsps⟩ := hsib us hus hus_ne hus_rd
    obtain ⟨b, c0, hb1, hlt_yz, hz_ev⟩ := hy1L_spec _ hz1L
    set y := y1L (K.leafNN (K.gOut j))
    have hlt_zu : (K.leafNN (K.gOut j)).val < (K.gOut j).val := by
      have hA := (Finset.mem_filter.mp (Finset.mem_sdiff.mp huhi).1).1
      obtain ⟨hL, hR, _⟩ := K.aout_children_gates _ hA
      have hltL := K.P.lines_left_lt (K.gOut j); rw [hL] at hltL
      have hltR := K.P.lines_right_lt (K.gOut j); rw [hR] at hltR
      dsimp only [leafNN]; split_ifs <;> assumption
    rcases K.gate_partition y with hyO | hy2L | hyFL | hy2A | hyZP | hy1A | hyU
    · exfalso; rw [K.hO_eq] at hyO; rcases Finset.mem_image.mp hyO with ⟨j', _, hyeq⟩
      have hjj' : j ≠ j' := fun h => by
        have h1 : y = K.gOut j := hyeq.symm.trans (congrArg K.gOut h.symm)
        rw [h1] at hlt_yz; omega
      exact out_coord_cannot_force_output_p8 K.Cmat K.hCmat j j' hjj' b hb1 false (xor c0 (xor cz (xor (K.neg j') false))) (K.majOutOf j)
        fun x hx hj' hxb => (hpair x hx).2.2 (by
          have htr' := K.htrace_out x hx j'; rw [hyeq, hj'] at htr'
          rw [hz_ev, htr', hxb]; cases c0 <;> cases cz <;> cases K.neg j' <;> decide)
    · exfalso; obtain ⟨c, d, cd, hc1, hd1, hcd, _, _, hy_ev⟩ := K.i2l_spec hy2L
      let T : Finset (Fin 513) := {b, c, d}
      have hT1 : ∀ a ∈ T, 1 ≤ a.val := fun a ha => by simp only [T, Finset.mem_insert, Finset.mem_singleton] at ha; rcases ha with rfl | rfl | rfl <;> assumption
      have hT4 : T.card ≤ 4 := le_trans (Finset.card_insert_le _ _) (by have := Finset.card_le_two (a := c) (b := d); omega)
      have hex_f : ∃ f : Fin 513 → Bool, xor c0 (xor (xor cd (xor (f c) (f d))) (f b)) = cz := by
        by_cases hbc : b = c
        · refine ⟨fun a => if a = d then xor c0 (xor cd cz) else false, ?_⟩
          simp only [hbc, hcd, ↓reduceIte]; cases c0 <;> cases cd <;> cases cz <;> decide
        · by_cases hbd : b = d
          · refine ⟨fun a => if a = c then xor c0 (xor cd cz) else false, ?_⟩
            simp only [hbd, Ne.symm hcd, ↓reduceIte]; cases c0 <;> cases cd <;> cases cz <;> decide
          · refine ⟨fun a => if a = b then xor c0 (xor cd cz) else false, ?_⟩
            simp only [Ne.symm hbc, Ne.symm hbd, ↓reduceIte]; cases c0 <;> cases cd <;> cases cz <;> decide
      obtain ⟨f, hf⟩ := hex_f
      exact finset4_513_cannot_force_output_p8 K.Cmat K.hCmat j T hT1 hT4 f (K.majOutOf j) fun x hx hm =>
        (hpair x hx).2.2 (by rw [hz_ev, hy_ev, hm c (by simp [T]), hm d (by simp [T]), hm b (by simp [T]), hf])
    · exfalso; obtain ⟨j', d, cd, hu'L, _, hd1, _, hy_ev⟩ := K.fl_spec hyFL
      have hjj' : j ≠ j' := fun h => by
        have ha := (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_sdiff.mp huhi).1).1).2
        have hl := (Finset.mem_filter.mp hu'L).2.1
        rw [← h] at hl; unfold isAndTypeB2Op at ha; simp [hl] at ha
      by_cases hbd : b = d
      · obtain ⟨k, hlo, hhi, hkj, hkj'⟩ := all4_output_pair_p8 j j' hjj' (!(K.majOutOf j)) (xor cd (xor c0 cz))
        have hne0 := zmod_ne_zero_of_unique_range_p8 hlo hhi
        have hvy := hy_ev _ hne0; rw [exact_b2_eval_at_unique_p8 K.Cmat K.hCmat hlo hhi j', hkj'] at hvy
        have htr_y := xor_solve_p8 hvy
        have hzv : K.P.trace (encodeSecpPoint ((k : ZMod Secp256k1.n) • Secp256k1.gen)) (.gate (K.leafNN (K.gOut j))) = cz := by
          rw [hz_ev, htr_y, hbd]; generalize encodeSecpPoint ((k : ZMod Secp256k1.n) • Secp256k1.gen) d = xd
          cases c0 <;> cases cd <;> cases cz <;> cases xd <;> decide
        have hf := (hpair _ hne0).2.2 hzv
        rw [exact_b2_eval_at_unique_p8 K.Cmat K.hCmat hlo hhi j, hkj] at hf; cases hm0 : K.majOutOf j <;> rw [hm0] at hf <;> cases hf
      · exact out_pair_coord_cannot_force_output_p8 K.Cmat K.hCmat j j' hjj' b d hb1 hd1 hbd (xor cd (xor c0 cz)) false false (K.majOutOf j)
          fun x hx hj' hxb hxd => (hpair x hx).2.2 (by
            have hvy := hy_ev x hx; rw [hj', hxd] at hvy; have htr_y := xor_solve_p8 hvy
            rw [hz_ev, htr_y, hxb]; cases c0 <;> cases cd <;> cases cz <;> decide)
    · exfalso; obtain ⟨c, d, cc, cd, majy, hc1, hd1, hcd, _, _, _, hcc, hcd_c⟩ := K.i2a_spec hy2A
      by_cases hbc : b = c
      · exact pair_coord_cannot_force_output_p8 K.Cmat K.hCmat j b d hb1 hd1 (by rw [hbc]; exact hcd) (xor c0 (xor cz majy)) cd (K.majOutOf j)
          fun x hx hxb hxd => (hpair x hx).2.2 (by rw [hz_ev, hcd_c _ hxd, hxb]; cases c0 <;> cases cz <;> cases majy <;> decide)
      · exact pair_coord_cannot_force_output_p8 K.Cmat K.hCmat j b c hb1 hc1 hbc (xor c0 (xor cz majy)) cc (K.majOutOf j)
          fun x hx hxb hxc => (hpair x hx).2.2 (by rw [hz_ev, hcc _ hxc, hxb]; cases c0 <;> cases cz <;> cases majy <;> decide)
    · exfalso
      have havoid : K.leftChild (K.gOut j) = y ∨ K.rightChild (K.gOut j) = y → y ∈ K.H := fun hread => by
        rcases K.ann_star.2.2 (K.gOut j) huhi with ⟨hL, _, _, _⟩ | ⟨hR, _, hLn, _⟩
        · rcases hread with hl | hr
          · exact hl ▸ hL
          · have hz : K.leafNN (K.gOut j) = y := by dsimp only [leafNN]; split_ifs; exact hr
            rw [hz] at hlt_yz; exact absurd hlt_yz (lt_irrefl _)
        · rcases hread with hl | hr
          · have hz : K.leafNN (K.gOut j) = y := by dsimp only [leafNN]; split_ifs; exact hl
            rw [hz] at hlt_yz; exact absurd hlt_yz (lt_irrefl _)
          · exact hr ▸ hR
      obtain ⟨j', cy', _, hne', _, hsp'⟩ := K.pzr_ctrl_canon hyZP (K.gOut j) havoid
      have hjj' : j ≠ j' := fun h => hne' (congrArg K.gOut h.symm)
      exact out_coord_cannot_force_output_p8 K.Cmat K.hCmat j j' hjj' b hb1 (!(K.majOutOf j')) (xor c0 (xor cz (!cy'))) (K.majOutOf j)
        fun x hx hj' hxb => (hpair x hx).2.2 (by rw [hz_ev, (hsp' x hx).2 hj', hxb]; cases c0 <;> cases cz <;> cases cy' <;> decide)
    · exfalso
      by_cases hby : b = K.coordOf y
      · by_cases hcz : xor c0 (xor (K.majOf y) (K.cInOf y)) = cz
        · exact single_coord_cannot_force_output_p8 K.Cmat K.hCmat j (K.coordOf y) (K.i1a_spec hy1A).1 (K.cInOf y) (K.majOutOf j)
            fun x hx hxy => (hpair x hx).2.2 (by rw [hz_ev, K.i1a_ctrl_in hy1A _ hxy, hby, hxy, hcz])
        · have hncz := bool_eq_not_of_ne_p8 hcz
          exact out_coord_cannot_force_output_p8 K.Cmat K.hCmat j js (Ne.symm hjsj) (K.coordOf y) (K.i1a_spec hy1A).1
            (!(K.majOutOf js)) (K.cInOf y) (!(K.majOutOf j)) fun x hx hms hxy =>
              (hsps x hx).2.1 hms (by rw [hz_ev, K.i1a_ctrl_in hy1A _ hxy, hby, hxy, hncz])
      · exact pair_coord_cannot_force_output_p8 K.Cmat K.hCmat j b (K.coordOf y) hb1 (K.i1a_spec hy1A).1 hby
          (xor c0 (xor cz (K.majOf y))) (K.cInOf y) (K.majOutOf j) fun x hx hxb hxy =>
            (hpair x hx).2.2 (by rw [hz_ev, K.i1a_ctrl_in hy1A _ hxy, hxb]; cases c0 <;> cases cz <;> cases K.majOf y <;> decide)
    · exact hyU
  refine Finset.card_le_card_of_injOn (fun u => y1L (K.leafNN u)) hmemU ?_
  intro u₁ hu₁ u₂ hu₂ heq; by_contra hne
  dsimp only at heq
  rcases Finset.mem_filter.mp hu₁ with ⟨h1hi, h1_1L⟩; rcases Finset.mem_filter.mp hu₂ with ⟨h2hi, h2_1L⟩
  obtain ⟨j₁, _, cz₁, rfl, hp₁, _, _⟩ := K.ann_hi_canon h1hi
  obtain ⟨j₂, _, cz₂, rfl, hp₂, hsib₂, ⟨us₂, hus₂, hus2_ne, hus2_rd⟩⟩ := K.ann_hi_canon h2hi
  obtain ⟨js₂, rfl, hjs2_2, hsps₂⟩ := hsib₂ us₂ hus₂ hus2_ne hus2_rd
  have hjne : j₁ ≠ j₂ := fun h => hne (congrArg K.gOut h)
  obtain ⟨b₁, c₁, hb1, _, hz1_ev⟩ := hy1L_spec _ h1_1L
  obtain ⟨b₂, c₂, hb2, _, hz2_ev⟩ := hy1L_spec _ h2_1L
  by_cases hb12 : b₁ = b₂
  · by_cases hpol : xor c₁ (xor c₂ (!cz₁)) = cz₂
    · obtain ⟨k, hlo, hhi, hk1, hk2⟩ := all4_output_pair_p8 j₁ j₂ hjne (!(K.majOutOf j₁)) (!(K.majOutOf j₂))
      have hne0 := zmod_ne_zero_of_unique_range_p8 hlo hhi
      have hz1v := ((hp₁ _ hne0).1.mp (by rw [exact_b2_eval_at_unique_p8 K.Cmat K.hCmat hlo hhi j₁, hk1])).2
      rw [hz1_ev] at hz1v; have hy1 := xor_solve_p8 hz1v.symm
      have hz2v : K.P.trace (encodeSecpPoint ((k : ZMod Secp256k1.n) • Secp256k1.gen)) (.gate (K.leafNN (K.gOut j₂))) = cz₂ := by
        rw [hz2_ev, ← heq, hy1, hb12]
        generalize encodeSecpPoint ((k : ZMod Secp256k1.n) • Secp256k1.gen) b₂ = xb
        cases c₁ <;> cases c₂ <;> cases cz₁ <;> cases cz₂ <;> cases xb <;> first | rfl | cases hpol
      have hf := (hp₂ _ hne0).2.2 hz2v
      rw [exact_b2_eval_at_unique_p8 K.Cmat K.hCmat hlo hhi j₂, hk2] at hf; cases hm0 : K.majOutOf j₂ <;> rw [hm0] at hf <;> cases hf
    · have hpol' : xor c₁ (xor c₂ (!cz₁)) = !cz₂ := bool_eq_not_of_ne_p8 hpol
      by_cases hj1s : j₁ = js₂
      · subst hj1s
        obtain ⟨k, hlo, hhi, hk1, hk2⟩ := all4_output_pair_p8 j₁ j₂ hjne (!(K.majOutOf j₁)) (K.majOutOf j₂)
        have hne0 := zmod_ne_zero_of_unique_range_p8 hlo hhi
        have hm1 : K.Cmat.eval (encodeSecpPoint ((k : ZMod Secp256k1.n) • Secp256k1.gen)) j₁ = !(K.majOutOf j₁) := by
          rw [exact_b2_eval_at_unique_p8 K.Cmat K.hCmat hlo hhi j₁, hk1]
        have hz1v := ((hp₁ _ hne0).1.mp hm1).2; rw [hz1_ev] at hz1v; have hy1 := xor_solve_p8 hz1v.symm
        have hz2v : K.P.trace (encodeSecpPoint ((k : ZMod Secp256k1.n) • Secp256k1.gen)) (.gate (K.leafNN (K.gOut j₂))) = !cz₂ := by
          rw [hz2_ev, ← heq, hy1, hb12]
          generalize encodeSecpPoint ((k : ZMod Secp256k1.n) • Secp256k1.gen) b₂ = xb
          cases c₁ <;> cases c₂ <;> cases cz₁ <;> cases cz₂ <;> cases xb <;> first | rfl | cases hpol'
        have hf := (hsps₂ _ hne0).2.1 hm1 hz2v
        rw [exact_b2_eval_at_unique_p8 K.Cmat K.hCmat hlo hhi j₂, hk2] at hf; cases hm0 : K.majOutOf j₂ <;> rw [hm0] at hf <;> cases hf
      · obtain ⟨k, hlo, hhi, hk1, hk2, hks⟩ := all8_output_triple_p8 j₁ j₂ js₂ hjne hj1s (Ne.symm hjs2_2)
          (!(K.majOutOf j₁)) (K.majOutOf j₂) (!(K.majOutOf js₂))
        have hne0 := zmod_ne_zero_of_unique_range_p8 hlo hhi
        have hz1v := ((hp₁ _ hne0).1.mp (by rw [exact_b2_eval_at_unique_p8 K.Cmat K.hCmat hlo hhi j₁, hk1])).2
        rw [hz1_ev] at hz1v; have hy1 := xor_solve_p8 hz1v.symm
        have hz2v : K.P.trace (encodeSecpPoint ((k : ZMod Secp256k1.n) • Secp256k1.gen)) (.gate (K.leafNN (K.gOut j₂))) = !cz₂ := by
          rw [hz2_ev, ← heq, hy1, hb12]
          generalize encodeSecpPoint ((k : ZMod Secp256k1.n) • Secp256k1.gen) b₂ = xb
          cases c₁ <;> cases c₂ <;> cases cz₁ <;> cases cz₂ <;> cases xb <;> first | rfl | cases hpol'
        have hf := (hsps₂ _ hne0).2.1 (by rw [exact_b2_eval_at_unique_p8 K.Cmat K.hCmat hlo hhi js₂, hks]) hz2v
        rw [exact_b2_eval_at_unique_p8 K.Cmat K.hCmat hlo hhi j₂, hk2] at hf; cases hm0 : K.majOutOf j₂ <;> rw [hm0] at hf <;> cases hf
  · exact out_pair_coord_cannot_force_output_p8 K.Cmat K.hCmat j₂ j₁ (Ne.symm hjne) b₁ b₂ hb1 hb2 hb12
      (!(K.majOutOf j₁)) false (xor c₁ (xor c₂ (xor (!cz₁) cz₂))) (K.majOutOf j₂) fun x hx hm1 hx1 hx2 => (hp₂ x hx).2.2 (by
        have hz1v := ((hp₁ x hx).1.mp hm1).2; rw [hz1_ev, hx1] at hz1v; have hy1 := xor_solve_p8 hz1v.symm
        rw [hz2_ev, ← heq, hy1, hx2]; cases c₁ <;> cases c₂ <;> cases cz₁ <;> cases cz₂ <;> decide)

private theorem full_fl_bound {s : ℕ} (K : P8Ctx s) :
    K.F_L.card ≤ K.I_0L.card + 2 * K.U.card +
      (if K.R_1 = 0 then 0 else ((K.R_1 + 1) / 2) * ((K.R_1 + 2) / 2)) +
      K.U.card * (K.U.card - 1) / 2 + (2 * K.E_iso.card + K.H.card) * K.U.card := by
  let F_0L : Finset (Fin s) := K.F_L.filter fun v => v ∈ K.I_0L
  let F_1L : Finset (Fin s) := K.F_L.filter fun v => v ∈ K.I_1L
  let F_0A : Finset (Fin s) := K.F_L.filter fun v => v ∈ K.I_0A
  have hF_part : K.F_L.card ≤ F_0L.card + F_1L.card + F_0A.card := by
    have hsub : K.F_L ⊆ F_0L ∪ F_1L ∪ F_0A := fun v hv => by
      rcases Finset.mem_image.mp hv with ⟨u, hu, rfl⟩
      have hnon := K.lmix_child_props.1 u hu
      rcases Finset.mem_union.mp hnon with h1L | h0
      · exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hv, h1L⟩))
      · rcases Finset.mem_filter.mp h0 with ⟨hI, hc0⟩
        rcases (isEssentialB2Op_iff_linear_or_andType _).mp (K.hnorm _).2 with hlin | hand
        · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hv, Finset.mem_filter.mpr ⟨hI, hc0, hlin⟩⟩))
        · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hv, Finset.mem_filter.mpr ⟨hI, hc0, hand⟩⟩)
    have h0 := Finset.card_le_card hsub
    have h1 := Finset.card_union_le (F_0L ∪ F_1L) F_0A
    have h2 := Finset.card_union_le F_0L F_1L
    omega
  -- 1. F_0L.card ≤ I_0L.card:
  have hF0L_le : F_0L.card ≤ K.I_0L.card := Finset.card_le_card fun v hv => (Finset.mem_filter.mp hv).2
  -- 2. F_1L.card ≤ U.card:
  have hF1L_le : F_1L.card ≤ K.U.card := by
    let y1L : Fin s → Fin s := fun v =>
      match (K.P.lines v).left, (K.P.lines v).right with
      | .input _, .gate y => y | .gate y, .input _ => y | _, _ => v
    have hy1L_spec : ∀ v ∈ K.I_1L, ∃ (b : Fin 513) (c0 : Bool), 1 ≤ b.val ∧ (y1L v).val < v.val ∧
        ∀ xb : Fin 513 → Bool, K.P.trace xb (.gate v) = xor c0 (xor (K.P.trace xb (.gate (y1L v))) (xb b)) := by
      intro v hv; obtain ⟨b, y, c0, hb1, hlt, hlr, hev⟩ := K.i1l_spec hv
      have hy : y1L v = y := by rcases hlr with ⟨p, q⟩ | ⟨p, q⟩ <;> simp [y1L, p, q]
      rw [hy]; exact ⟨b, c0, hb1, hlt, hev⟩
    have hmemU : ∀ v ∈ F_1L, y1L v ∈ K.U := by
      intro v hv; rcases Finset.mem_filter.mp hv with ⟨hvFL, hv1L⟩
      obtain ⟨j, a, cu, huL, hlm, ha1, hlt_vu, hjev⟩ := K.fl_spec hvFL
      obtain ⟨b, cv, hb1, hlt_yv, hvev⟩ := hy1L_spec v hv1L
      set y := y1L v
      rcases K.gate_partition y with hyO | hy2L | hyFL | hy2A | hyZP | hy1A | hyU
      · exfalso; rw [K.hO_eq] at hyO; rcases Finset.mem_image.mp hyO with ⟨j', _, hyeq⟩
        have hjj' : j ≠ j' := fun h => by rw [h, hyeq] at hlt_vu; omega
        let T : Finset (Fin 513) := {a, b}
        have hT1 : ∀ d ∈ T, 1 ≤ d.val := fun d hd => by simp only [T, Finset.mem_insert, Finset.mem_singleton] at hd; rcases hd with rfl | rfl <;> assumption
        have hT3 : T.card ≤ 3 := le_trans (Finset.card_le_two (a := a) (b := b)) (by decide)
        exact out_finset3_513_cannot_force_output_p8 K.Cmat K.hCmat j j' hjj' T hT1 hT3 false (fun _ => false)
          (xor cu (xor (xor cv (xor (xor (K.neg j') false) false)) false)) fun x hx hj' hm => by
            have htr' := K.htrace_out x hx j'; rw [hyeq, hj'] at htr'
            rw [hjev x hx, hvev, htr', hm a (by simp [T]), hm b (by simp [T])]
      · exfalso; obtain ⟨c, d, cd, hc1, hd1, _, _, _, hy_ev⟩ := K.i2l_spec hy2L
        let T : Finset (Fin 513) := {a, b, c, d}
        have hT1 : ∀ e ∈ T, 1 ≤ e.val := fun e he => by simp only [T, Finset.mem_insert, Finset.mem_singleton] at he; rcases he with rfl | rfl | rfl | rfl <;> assumption
        have hT4 : T.card ≤ 4 := le_trans (Finset.card_insert_le _ _) (le_trans (Nat.add_le_add_right (Finset.card_insert_le _ _) _) (by have := Finset.card_le_two (a := c) (b := d); omega))
        exact finset4_513_cannot_force_output_p8 K.Cmat K.hCmat j T hT1 hT4 (fun _ => false)
          (xor cu (xor (xor cv (xor (xor cd (xor false false)) false)) false)) fun x hx hm => by
            rw [hjev x hx, hvev, hy_ev, hm a (by simp [T]), hm b (by simp [T]), hm c (by simp [T]), hm d (by simp [T])]
      · exfalso; obtain ⟨j', d, cd, _, hlm', hd1, _, hy_ev⟩ := K.fl_spec hyFL
        have hjj' : j ≠ j' := fun h => by rw [← h, hlm] at hlm'; rw [hlm'] at hlt_yv; exact lt_irrefl _ hlt_yv
        let T : Finset (Fin 513) := {a, b, d}
        have hT1 : ∀ e ∈ T, 1 ≤ e.val := fun e he => by simp only [T, Finset.mem_insert, Finset.mem_singleton] at he; rcases he with rfl | rfl | rfl <;> assumption
        have hT3 : T.card ≤ 3 := le_trans (Finset.card_insert_le _ _) (by have := Finset.card_le_two (a := b) (b := d); omega)
        exact out_finset3_513_cannot_force_output_p8 K.Cmat K.hCmat j j' hjj' T hT1 hT3 false (fun _ => false)
          (xor cu (xor (xor cv (xor (xor cd false) false)) false)) fun x hx hj' hm => by
            have hvy := hy_ev x hx; rw [hj', hm d (by simp [T])] at hvy
            have htr_y : K.P.trace (encodeSecpPoint (x • Secp256k1.gen)) (.gate y) = xor cd false := by
              have hs := xor_solve_p8 hvy; rw [hs]; cases cd <;> decide
            rw [hjev x hx, hvev, htr_y, hm a (by simp [T]), hm b (by simp [T])]
      · exfalso; obtain ⟨c, _, cc, _, majy, hc1, _, _, _, _, _, hcc, _⟩ := K.i2a_spec hy2A
        let T : Finset (Fin 513) := {a, b, c}
        have hT1 : ∀ e ∈ T, 1 ≤ e.val := fun e he => by simp only [T, Finset.mem_insert, Finset.mem_singleton] at he; rcases he with rfl | rfl | rfl <;> assumption
        have hT4 : T.card ≤ 4 := le_trans (Finset.card_insert_le _ _) (by have := Finset.card_le_two (a := b) (b := c); omega)
        let f : Fin 513 → Bool := fun e => if e = c then cc else false
        exact finset4_513_cannot_force_output_p8 K.Cmat K.hCmat j T hT1 hT4 f
          (xor cu (xor (xor cv (xor majy (f b))) (f a))) fun x hx hm => by
            rw [hjev x hx, hvev, hcc _ (by simpa [f] using hm c (by simp [T])), hm b (by simp [T]), hm a (by simp [T])]
      · exfalso; obtain ⟨u', j', cy', maj', hu'A, rfl, _, hsp'⟩ := K.pzr_ctrl hyZP
        have hjj' : j ≠ j' := fun h => by
          have ha := (Finset.mem_filter.mp hu'A).2; have hl := (Finset.mem_filter.mp huL).2.1
          rw [← h] at ha; unfold isAndTypeB2Op at ha; simp [hl] at ha
        let T : Finset (Fin 513) := {a, b}
        have hT1 : ∀ e ∈ T, 1 ≤ e.val := fun e he => by simp only [T, Finset.mem_insert, Finset.mem_singleton] at he; rcases he with rfl | rfl <;> assumption
        have hT3 : T.card ≤ 3 := le_trans (Finset.card_le_two (a := a) (b := b)) (by decide)
        exact out_finset3_513_cannot_force_output_p8 K.Cmat K.hCmat j j' hjj' T hT1 hT3 (!maj') (fun _ => false)
          (xor cu (xor (xor cv (xor (!cy') false)) false)) fun x hx hj' hm => by
            rw [hjev x hx, hvev, (hsp' x hx).2 hj', hm a (by simp [T]), hm b (by simp [T])]
      · exfalso
        let T : Finset (Fin 513) := {a, b, K.coordOf y}
        have hT1 : ∀ e ∈ T, 1 ≤ e.val := fun e he => by
          simp only [T, Finset.mem_insert, Finset.mem_singleton] at he
          rcases he with rfl | rfl | rfl; exact ha1; exact hb1; exact (K.i1a_spec hy1A).1
        have hT4 : T.card ≤ 4 := le_trans (Finset.card_insert_le _ _) (by have := Finset.card_le_two (a := b) (b := K.coordOf y); omega)
        let f : Fin 513 → Bool := fun e => if e = K.coordOf y then K.cInOf y else false
        exact finset4_513_cannot_force_output_p8 K.Cmat K.hCmat j T hT1 hT4 f
          (xor cu (xor (xor cv (xor (K.majOf y) (f b))) (f a))) fun x hx hm => by
            rw [hjev x hx, hvev, K.i1a_ctrl_in hy1A _ (by simpa [f] using hm (K.coordOf y) (by simp [T])), hm b (by simp [T]), hm a (by simp [T])]
      · exact hyU
    refine Finset.card_le_card_of_injOn y1L hmemU ?_
    intro v₁ hv₁ v₂ hv₂ heq; by_contra hne
    obtain ⟨j₁, a₁, cu₁, _, hlm₁, ha1, _, hjev₁⟩ := K.fl_spec (Finset.mem_filter.mp hv₁).1
    obtain ⟨j₂, a₂, cu₂, _, hlm₂, ha2, _, hjev₂⟩ := K.fl_spec (Finset.mem_filter.mp hv₂).1
    have hjne : j₁ ≠ j₂ := fun h => hne (by rw [← hlm₁, ← hlm₂, h])
    obtain ⟨b₁, cv₁, hb1, _, hvev₁⟩ := hy1L_spec v₁ (Finset.mem_filter.mp hv₁).2
    obtain ⟨b₂, cv₂, hb2, _, hvev₂⟩ := hy1L_spec v₂ (Finset.mem_filter.mp hv₂).2
    apply no_pair_xor_list_p8 K.Cmat K.hCmat j₁ j₂ hjne (xor (xor cu₁ cv₁) (xor cu₂ cv₂)) [a₁, b₁, a₂, b₂]
      (fun d hd => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hd; rcases hd with rfl | rfl | rfl | rfl <;> assumption)
    intro x hx
    rw [hjev₁ x hx, hjev₂ x hx, hvev₁, hvev₂, heq]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
    have hxz : ∀ a b : Bool, b2z (xor a b) = b2z a + b2z b := fun a b => by cases a <;> cases b <;> decide
    have h2 : (2 : ZMod 2) = 0 := by decide
    simp only [hxz]; ring_nf; rw [h2]; ring
  -- 3. F_0A decomposition via P_spec:
  let P_spec : Finset (Fin s) := K.H ∪ (K.E_iso.biUnion fun u => {K.leftChild u, K.rightChild u})
  have hPspec_card : P_spec.card ≤ 2 * K.E_iso.card + K.H.card := by
    have h1 := Finset.card_union_le K.H (K.E_iso.biUnion fun u => {K.leftChild u, K.rightChild u})
    have h2 : (K.E_iso.biUnion fun u => {K.leftChild u, K.rightChild u}).card ≤ 2 * K.E_iso.card := by
      calc (K.E_iso.biUnion fun u => {K.leftChild u, K.rightChild u}).card
          ≤ ∑ u ∈ K.E_iso, ({K.leftChild u, K.rightChild u} : Finset (Fin s)).card := Finset.card_biUnion_le
        _ ≤ ∑ _u ∈ K.E_iso, 2 := Finset.sum_le_sum fun u _ => Finset.card_le_two
        _ = 2 * K.E_iso.card := by simp [mul_comm]
    dsimp only [P_spec]
    omega
  have hPspec_sub : P_spec ⊆ K.P_NN := fun y hy => by
    rcases Finset.mem_union.mp hy with hH | hE
    · exact (Finset.mem_filter.mp hH).1
    · rcases Finset.mem_biUnion.mp hE with ⟨u, hu, hyu⟩
      exact Finset.mem_biUnion.mpr ⟨u, (Finset.mem_filter.mp hu).1, hyu⟩
  -- Helper: classify EVERY child y of v ∈ F_0A!
  have hchild_spec : ∀ v ∈ F_0A, ∀ (y : Fin s) (cy majv : Bool),
      (K.leftChild v = y ∨ K.rightChild v = y) →
      (∀ xb : Fin 513 → Bool, K.P.trace xb (.gate y) = cy → K.P.trace xb (.gate v) = majv) →
      (y ∈ K.S_1A ∧ K.majOf y = !cy) ∨
      (y ∈ P_spec ∧ ∃ j' : Fin 256, K.gOut j' ∈ K.A_NN ∧
        ∀ x : ZMod Secp256k1.n, x ≠ 0 → K.Cmat.eval (encodeSecpPoint (x • Secp256k1.gen)) j' = !(K.majOutOf j') →
          K.P.trace (encodeSecpPoint (x • Secp256k1.gen)) (.gate y) = !cy) ∨
      y ∈ K.U := by
    intro v hv y cy majv hy_ch hcy
    rcases Finset.mem_filter.mp hv with ⟨hvFL, hv0A⟩
    obtain ⟨j, a, cu, huL, hlm, ha1, hlt_vu, hjev⟩ := K.fl_spec hvFL
    have hsp0 := K.i0a_spec hv0A
    have hlt_yv : y.val < v.val := by rcases hy_ch with h | h <;> rw [← h]; exact hsp0.2.2.2.1; exact hsp0.2.2.2.2.1
    rcases K.gate_partition y with hyO | hy2L | hyFL | hy2A | hyZP | hy1A | hyU
    · exfalso; rw [K.hO_eq] at hyO; rcases Finset.mem_image.mp hyO with ⟨j', _, hyeq⟩
      have hjj' : j ≠ j' := fun h => by rw [h, hyeq] at hlt_vu; omega
      exact out_coord_cannot_force_output_p8 K.Cmat K.hCmat j j' hjj' a ha1 (xor (K.neg j') cy) false (xor cu (xor majv false))
        fun x hx hj' hxa => by
          have htr' := K.htrace_out x hx j'; rw [hyeq, hj'] at htr'
          have hyc : K.P.trace (encodeSecpPoint (x • Secp256k1.gen)) (.gate y) = cy := by
            rw [htr']; cases K.neg j' <;> cases cy <;> decide
          rw [hjev x hx, hcy _ hyc, hxa]
    · exfalso; obtain ⟨b, c, cb, hb1, hc1, hbc, _, _, hy_ev⟩ := K.i2l_spec hy2L
      let T : Finset (Fin 513) := {a, b, c}
      have hT1 : ∀ d ∈ T, 1 ≤ d.val := fun d hd => by simp only [T, Finset.mem_insert, Finset.mem_singleton] at hd; rcases hd with rfl | rfl | rfl <;> assumption
      have hT4 : T.card ≤ 4 := le_trans (Finset.card_insert_le _ _) (by have := Finset.card_le_two (a := b) (b := c); omega)
      have hex_f : ∃ f : Fin 513 → Bool, xor cb (xor (f b) (f c)) = cy := by
        refine ⟨fun d => if d = c then xor cb cy else false, ?_⟩
        simp only [hbc, ↓reduceIte]; cases cb <;> cases cy <;> decide
      obtain ⟨f, hf⟩ := hex_f
      exact finset4_513_cannot_force_output_p8 K.Cmat K.hCmat j T hT1 hT4 f (xor cu (xor majv (f a))) fun x hx hm => by
        have hyc : K.P.trace (encodeSecpPoint (x • Secp256k1.gen)) (.gate y) = cy := by
          rw [hy_ev, hm b (by simp [T]), hm c (by simp [T]), hf]
        rw [hjev x hx, hcy _ hyc, hm a (by simp [T])]
    · exfalso; obtain ⟨j', d, cd, _, hlm', hd1, _, hy_ev⟩ := K.fl_spec hyFL
      have hjj' : j ≠ j' := fun h => by rw [← h, hlm] at hlm'; rw [hlm'] at hlt_yv; exact lt_irrefl _ hlt_yv
      let T : Finset (Fin 513) := {a, d}
      have hT1 : ∀ e ∈ T, 1 ≤ e.val := fun e he => by simp only [T, Finset.mem_insert, Finset.mem_singleton] at he; rcases he with rfl | rfl <;> assumption
      have hT3 : T.card ≤ 3 := le_trans (Finset.card_le_two (a := a) (b := d)) (by decide)
      exact out_finset3_513_cannot_force_output_p8 K.Cmat K.hCmat j j' hjj' T hT1 hT3 (xor cd cy) (fun _ => false) (xor cu (xor majv false))
        fun x hx hj' hm => by
          have hvy := hy_ev x hx; rw [hj', hm d (by simp [T])] at hvy
          have hyc : K.P.trace (encodeSecpPoint (x • Secp256k1.gen)) (.gate y) = cy := by
            have hs := xor_solve_p8 hvy; rw [hs]; cases cd <;> cases cy <;> decide
          rw [hjev x hx, hcy _ hyc, hm a (by simp [T])]
    · exfalso; obtain ⟨b, c, cb, cc, majy, hb1, hc1, hbc, _, _, hspy, hcb, _⟩ := K.i2a_spec hy2A
      let T : Finset (Fin 513) := {a, b, c}
      have hT1 : ∀ d ∈ T, 1 ≤ d.val := fun d hd => by simp only [T, Finset.mem_insert, Finset.mem_singleton] at hd; rcases hd with rfl | rfl | rfl <;> assumption
      have hT4 : T.card ≤ 4 := le_trans (Finset.card_insert_le _ _) (by have := Finset.card_le_two (a := b) (b := c); omega)
      have hex_f : ∃ f : Fin 513 → Bool, ∀ xb : Fin 513 → Bool, (∀ d ∈ T, xb d = f d) → K.P.trace xb (.gate y) = cy := by
        by_cases hmy : majy = cy
        · exact ⟨fun d => if d = b then cb else false, fun xb hm => (hcb xb (by simpa using hm b (by simp [T]))).trans hmy⟩
        · exact ⟨fun d => if d = b then !cb else if d = c then !cc else false, fun xb hm =>
            ((hspy xb).mpr ⟨by simpa using hm b (by simp [T]), by
              have hc' := hm c (by simp [T])
              by_cases hbc' : c = b
              · exfalso; exact hbc hbc'.symm
              · simpa [hbc'] using hc'⟩).trans (bool_eq_not_of_ne_p8 (Ne.symm hmy)).symm⟩
      obtain ⟨f, hf⟩ := hex_f
      exact finset4_513_cannot_force_output_p8 K.Cmat K.hCmat j T hT1 hT4 f (xor cu (xor majv (f a))) fun x hx hm => by
        rw [hjev x hx, hcy _ (hf _ hm), hm a (by simp [T])]
    · rcases Finset.mem_union.mp hyZP with hZ | hP
      · exfalso; rcases Finset.mem_image.mp hZ with ⟨u', hu'MN, rfl⟩
        obtain ⟨hmS', _, j', cz', maj', rfl, hamn'⟩ := K.amn_spec hu'MN
        have hjj' : j ≠ j' := fun h => by
          have ha := (Finset.mem_filter.mp (Finset.mem_filter.mp hu'MN).1).2; have hl := (Finset.mem_filter.mp huL).2.1
          rw [← h] at ha; unfold isAndTypeB2Op at ha; simp [hl] at ha
        by_cases hcz : cz' = cy
        · let T : Finset (Fin 513) := {a, K.coordOf (K.mMN (K.gOut j'))}
          have hT1 : ∀ d ∈ T, 1 ≤ d.val := fun d hd => by
            simp only [T, Finset.mem_insert, Finset.mem_singleton] at hd
            rcases hd with rfl | rfl; exact ha1; exact (K.i1a_spec (Finset.mem_sdiff.mp hmS').1).1
          have hT3 : T.card ≤ 3 := le_trans (Finset.card_le_two (a := a) (b := K.coordOf (K.mMN (K.gOut j')))) (by decide)
          let f : Fin 513 → Bool := fun d => if d = K.coordOf (K.mMN (K.gOut j')) then K.cInOf (K.mMN (K.gOut j')) else false
          exact out_finset3_513_cannot_force_output_p8 K.Cmat K.hCmat j j' hjj' T hT1 hT3 maj' f (xor cu (xor majv (f a)))
            fun x hx hj' hm => by
              have hzm := (hamn' x hx).2.2.2 (by simpa [f] using hm (K.coordOf (K.mMN (K.gOut j'))) (by simp [T])) hj'
              rw [hjev x hx, hcy _ (hzm.trans hcz), hm a (by simp [T])]
        · have hnot : (!cz') = cy := (bool_eq_not_of_ne_p8 (Ne.symm hcz)).symm
          exact out_coord_cannot_force_output_p8 K.Cmat K.hCmat j j' hjj' a ha1 (!maj') false (xor cu (xor majv false))
            fun x hx hj' hxa => by rw [hjev x hx, hcy _ (((hamn' x hx).2.1 hj').trans hnot), hxa]
      · right; left
        rcases Finset.mem_biUnion.mp hP with ⟨u', hu'NN, hyu'⟩
        have hu'A := (Finset.mem_filter.mp hu'NN).1
        rcases Finset.mem_filter.mp hu'A with ⟨hu'O, _⟩; rw [K.hO_eq] at hu'O; rcases Finset.mem_image.mp hu'O with ⟨j', _, rfl⟩
        have hjj' : j ≠ j' := fun h => by
          have ha := (Finset.mem_filter.mp hu'A).2; have hl := (Finset.mem_filter.mp huL).2.1
          rw [← h] at ha; unfold isAndTypeB2Op at ha; simp [hl] at ha
        have hsp' := K.aout_canon hu'A
        simp only [Finset.mem_insert, Finset.mem_singleton] at hyu'
        have hcy'_ex : ∃ cy' : Bool, ∀ x : ZMod Secp256k1.n, x ≠ 0 →
            K.Cmat.eval (encodeSecpPoint (x • Secp256k1.gen)) j' = !(K.majOutOf j') →
            K.P.trace (encodeSecpPoint (x • Secp256k1.gen)) (.gate y) = !cy' := by
          rcases hyu' with rfl | rfl
          · exact ⟨(andTypeTripleP8 (K.P.lines (K.gOut j')).op).1, fun x hx hm => ((hsp' x hx).1.mp hm).1⟩
          · exact ⟨(andTypeTripleP8 (K.P.lines (K.gOut j')).op).2.1, fun x hx hm => ((hsp' x hx).1.mp hm).2⟩
        obtain ⟨cy', hcy'⟩ := hcy'_ex
        have hceq : cy' = cy := by
          by_contra hnc; have hnot : (!cy') = cy := (bool_eq_not_of_ne_p8 (Ne.symm hnc)).symm
          exact out_coord_cannot_force_output_p8 K.Cmat K.hCmat j j' hjj' a ha1 (!(K.majOutOf j')) false (xor cu (xor majv false))
            fun x hx hj' hxa => by rw [hjev x hx, hcy _ ((hcy' x hx hj').trans hnot), hxa]
        subst hceq
        have hy_pspec : y ∈ P_spec := by
          by_contra hnP
          have hnotH : y ∉ K.H := fun hH => hnP (Finset.mem_union_left _ hH)
          have hu'hi : K.gOut j' ∈ K.A_NN_hi := Finset.mem_sdiff.mpr ⟨hu'NN, fun hE =>
            hnP (Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨K.gOut j', hE, by simp only [Finset.mem_insert, Finset.mem_singleton]; exact hyu'⟩))⟩
          obtain ⟨j_eq, _, cz', hj'eq, hp', hsib', ⟨us, hus, hus_ne, hus_rd⟩⟩ := K.ann_hi_canon hu'hi
          have hj_same : j' = j_eq := K.gOut_inj hj'eq
          subst hj_same
          obtain ⟨js, rfl, hjsj', hsps'⟩ := hsib' us hus hus_ne hus_rd
          have hjs_ne_j : j ≠ js := fun h => by
            have ha := (Finset.mem_filter.mp (Finset.mem_filter.mp hus).1).2; have hl := (Finset.mem_filter.mp huL).2.1
            rw [← h] at ha; unfold isAndTypeB2Op at ha; simp [hl] at ha
          have hy_leaf : y = K.leafNN (K.gOut j') := by
            rcases K.ann_star.2.2 (K.gOut j') hu'hi with ⟨hLH, _, _, _⟩ | ⟨hRH, _, hLnH, _⟩
            · rcases hyu' with rfl | rfl
              · exact absurd hLH hnotH
              · dsimp only [leafNN]; split_ifs; rfl
            · rcases hyu' with rfl | rfl
              · dsimp only [leafNN]; split_ifs; rfl
              · exact absurd hRH hnotH
          have hcz_eq : cz' = cy' := by
            by_contra hnc; have hnot : (!cz') = cy' := (bool_eq_not_of_ne_p8 (Ne.symm hnc)).symm
            exact out_coord_cannot_force_output_p8 K.Cmat K.hCmat j j' hjj' a ha1 (!(K.majOutOf j')) false (xor cu (xor majv false))
              fun x hx hj' hxa => by
                have hz := ((hp' x hx).1.mp hj').2; rw [← hy_leaf] at hz
                rw [hjev x hx, hcy _ (hz.trans hnot), hxa]
          exact two_out_coord_cannot_force_output_p8 K.Cmat K.hCmat j j' js hjj' hjs_ne_j (Ne.symm hjsj') a ha1
            (K.majOutOf j') (!(K.majOutOf js)) false (xor cu (xor majv false)) fun x hx hm' hms hxa => by
              have hz := (hsps' x hx).2.2 hms hm'; rw [← hy_leaf, hcz_eq] at hz
              rw [hjev x hx, hcy _ hz, hxa]
        exact ⟨hy_pspec, j', hu'NN, hcy'⟩
    · left
      have hmy : K.majOf y = !cy := by
        apply bool_eq_not_of_ne_p8; intro heq
        let T : Finset (Fin 513) := {a, K.coordOf y}
        have hT1 : ∀ d ∈ T, 1 ≤ d.val := fun d hd => by
          simp only [T, Finset.mem_insert, Finset.mem_singleton] at hd; rcases hd with rfl | rfl; exact ha1; exact (K.i1a_spec hy1A).1
        have hT4 : T.card ≤ 4 := le_trans (Finset.card_le_two (a := a) (b := K.coordOf y)) (by decide)
        let f : Fin 513 → Bool := fun d => if d = K.coordOf y then K.cInOf y else false
        exact finset4_513_cannot_force_output_p8 K.Cmat K.hCmat j T hT1 hT4 f (xor cu (xor majv (f a))) fun x hx hm => by
          rw [hjev x hx, hcy _ ((K.i1a_ctrl_in hy1A _ (by simpa [f] using hm (K.coordOf y) (by simp [T]))).trans heq), hm a (by simp [T])]
      have hyS : y ∈ K.S_1A := Finset.mem_sdiff.mpr ⟨hy1A, fun hR => by
        obtain ⟨_, uM, jM, majM, huM, rfl, hM⟩ := K.lmm_rmm_ctrl (Finset.mem_union_right _ hR)
        have hjjM : j ≠ jM := fun h => by
          have ha := (Finset.mem_filter.mp (Finset.mem_filter.mp huM).1).2; have hl := (Finset.mem_filter.mp huL).2.1
          rw [← h] at ha; unfold isAndTypeB2Op at ha; simp [hl] at ha
        let T : Finset (Fin 513) := {a, K.coordOf y}
        have hT1 : ∀ d ∈ T, 1 ≤ d.val := fun d hd => by
          simp only [T, Finset.mem_insert, Finset.mem_singleton] at hd; rcases hd with rfl | rfl; exact ha1; exact (K.i1a_spec hy1A).1
        have hT3 : T.card ≤ 3 := le_trans (Finset.card_le_two (a := a) (b := K.coordOf y)) (by decide)
        let f : Fin 513 → Bool := fun d => if d = K.coordOf y then !(K.cInOf y) else false
        exact out_finset3_513_cannot_force_output_p8 K.Cmat K.hCmat j jM hjjM T hT1 hT3 majM f (xor cu (xor majv (f a)))
          fun x hx hmM hm => by
            have hy_v := (hM x hx).2 (by simpa [f] using hm (K.coordOf y) (by simp [T])) hmM
            rw [hmy, Bool.not_not] at hy_v; rw [hjev x hx, hcy _ hy_v, hm a (by simp [T])]⟩
      exact ⟨hyS, hmy⟩
    · exact Or.inr (Or.inr hyU)
  -- Partition F_0A into 4 buckets: (S_1A, S_1A), (S_1A, U), (P_spec, U), (U, U)!
  let FL_SS := F_0A.filter fun v => K.leftChild v ∈ K.S_1A ∧ K.rightChild v ∈ K.S_1A
  let FL_UU := F_0A.filter fun v => K.leftChild v ∈ K.U ∧ K.rightChild v ∈ K.U
  let FL_SU := (F_0A \ (FL_SS ∪ FL_UU)).filter fun v => K.yUOf v ∈ K.S_1A
  let FL_PU := (F_0A \ (FL_SS ∪ FL_UU)) \ FL_SU
  have hF0A_split : F_0A.card ≤ FL_SS.card + FL_UU.card + FL_SU.card + FL_PU.card := by
    have h1 : FL_PU.card + FL_SU.card = (F_0A \ (FL_SS ∪ FL_UU)).card :=
      Finset.card_sdiff_add_card_eq_card (Finset.filter_subset (fun v => K.yUOf v ∈ K.S_1A) (F_0A \ (FL_SS ∪ FL_UU)))
    have hsub : FL_SS ∪ FL_UU ⊆ F_0A := Finset.union_subset (Finset.filter_subset _ _) (Finset.filter_subset _ _)
    have h2 := Finset.card_sdiff_add_card_eq_card hsub
    have h3 := Finset.card_union_le FL_SS FL_UU
    omega
  -- Helper: if two distinct v₁, v₂ ∈ F_0A have the SAME minority set (v₁ = !m₁ ↔ v₂ = !m₂), contradiction via dual800!
  have hno_same_min : ∀ (v₁ v₂ : Fin s) (m₁ m₂ : Bool), v₁ ∈ F_0A → v₂ ∈ F_0A → v₁ ≠ v₂ →
      (∀ xb : Fin 513 → Bool, K.P.trace xb (.gate v₁) = !m₁ ↔ K.P.trace xb (.gate v₂) = !m₂) → False := by
    intro v₁ v₂ m₁ m₂ hv₁ hv₂ hne hiff
    obtain ⟨j₁, a₁, c₁, _, hlm₁, ha1, _, hev₁⟩ := K.fl_spec (Finset.mem_filter.mp hv₁).1
    obtain ⟨j₂, a₂, c₂, _, hlm₂, ha2, _, hev₂⟩ := K.fl_spec (Finset.mem_filter.mp hv₂).1
    have hjne : j₁ ≠ j₂ := fun h => hne (by rw [← hlm₁, ← hlm₂, h])
    apply no_pair_xor_list_p8 K.Cmat K.hCmat j₁ j₂ hjne (xor (xor c₁ c₂) (xor m₁ m₂)) [a₁, a₂]
      (fun d hd => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hd; rcases hd with rfl | rfl <;> assumption)
    intro x hx
    have hv_rel : xor (K.P.trace (encodeSecpPoint (x • Secp256k1.gen)) (.gate v₁))
                      (K.P.trace (encodeSecpPoint (x • Secp256k1.gen)) (.gate v₂)) = xor m₁ m₂ := by
      have hi := hiff (encodeSecpPoint (x • Secp256k1.gen))
      have haux : ∀ a b c d : Bool, (a = !c ↔ b = !d) → xor a b = xor c d := fun a b c d h => by
        cases a <;> cases b <;> cases c <;> cases d <;> simp at h ⊢
      exact haux _ _ _ _ hi
    rw [hev₁ x hx, hev₂ x hx]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
    have hxz : ∀ a b : Bool, b2z (xor a b) = b2z a + b2z b := fun a b => by cases a <;> cases b <;> decide
    have hrel_z : b2z (K.P.trace (encodeSecpPoint (x • Secp256k1.gen)) (.gate v₁)) +
                  b2z (K.P.trace (encodeSecpPoint (x • Secp256k1.gen)) (.gate v₂)) = b2z m₁ + b2z m₂ := by
      rw [← hxz, ← hxz, hv_rel]
    simp only [hxz]
    calc (b2z c₁ + (b2z (K.P.trace (encodeSecpPoint (x • Secp256k1.gen)) (.gate v₁)) + b2z (encodeSecpPoint (x • Secp256k1.gen) a₁))) +
         (b2z c₂ + (b2z (K.P.trace (encodeSecpPoint (x • Secp256k1.gen)) (.gate v₂)) + b2z (encodeSecpPoint (x • Secp256k1.gen) a₂)))
        = (b2z c₁ + b2z c₂) + (b2z (K.P.trace (encodeSecpPoint (x • Secp256k1.gen)) (.gate v₁)) + b2z (K.P.trace (encodeSecpPoint (x • Secp256k1.gen)) (.gate v₂))) +
          (b2z (encodeSecpPoint (x • Secp256k1.gen) a₁) + b2z (encodeSecpPoint (x • Secp256k1.gen) a₂)) := by ring
      _ = (b2z c₁ + b2z c₂) + (b2z m₁ + b2z m₂) +
          (b2z (encodeSecpPoint (x • Secp256k1.gen) a₁) + b2z (encodeSecpPoint (x • Secp256k1.gen) a₂)) := by rw [hrel_z]
      _ = (b2z c₁ + b2z c₂ + (b2z m₁ + b2z m₂)) +
          (b2z (encodeSecpPoint (x • Secp256k1.gen) a₁) + b2z (encodeSecpPoint (x • Secp256k1.gen) a₂)) := by ring
  -- Helper: opposite polarity on a shared child y of v₁ ≠ v₂ ∈ F_0A is impossible!
  have hno_opp_shared : ∀ (v₁ v₂ y : Fin s) (c₁ c₂ m₁ m₂ : Bool), v₁ ∈ F_0A → v₂ ∈ F_0A → v₁ ≠ v₂ →
      c₁ ≠ c₂ →
      (∀ xb : Fin 513 → Bool, K.P.trace xb (.gate v₁) = !m₁ → K.P.trace xb (.gate y) = !c₁) →
      (∀ xb : Fin 513 → Bool, K.P.trace xb (.gate y) = c₂ → K.P.trace xb (.gate v₂) = m₂) → False := by
    intro v₁ v₂ y c₁ c₂ m₁ m₂ hv₁ hv₂ hne hnc h1 h2
    have hnot : (!c₁) = c₂ := (bool_eq_not_of_ne_p8 (Ne.symm hnc)).symm
    obtain ⟨j₁, a₁, cu₁, _, hlm₁, ha1, _, hev₁⟩ := K.fl_spec (Finset.mem_filter.mp hv₁).1
    obtain ⟨j₂, a₂, cu₂, _, hlm₂, ha2, _, hev₂⟩ := K.fl_spec (Finset.mem_filter.mp hv₂).1
    have hjne : j₁ ≠ j₂ := fun h => hne (by rw [← hlm₁, ← hlm₂, h])
    let T : Finset (Fin 513) := {a₁, a₂}
    have hT1 : ∀ d ∈ T, 1 ≤ d.val := fun d hd => by simp only [T, Finset.mem_insert, Finset.mem_singleton] at hd; rcases hd with rfl | rfl <;> assumption
    have hT3 : T.card ≤ 3 := le_trans (Finset.card_le_two (a := a₁) (b := a₂)) (by decide)
    exact out_finset3_513_cannot_force_output_p8 K.Cmat K.hCmat j₂ j₁ (Ne.symm hjne) T hT1 hT3 (xor cu₁ (!m₁)) (fun _ => false) (xor cu₂ m₂)
      fun x hx hj1 hm => by
        have hv1 := hev₁ x hx; rw [hj1, hm a₁ (by simp [T])] at hv1
        have hvm1 : K.P.trace (encodeSecpPoint (x • Secp256k1.gen)) (.gate v₁) = !m₁ := by
          have hs := xor_solve_p8 hv1; rw [hs]; cases cu₁ <;> cases m₁ <;> decide
        have hvm2 := h2 _ ((h1 _ hvm1).trans hnot)
        rw [hev₂ x hx, hvm2, hm a₂ (by simp [T])]; cases cu₂ <;> cases m₂ <;> decide
  -- Show (P_spec, S_1A) and (P_spec, P_spec) are impossible, so FL_PU has eUOf ∈ U and yUOf ∈ P_spec!
  have hPU_spec : ∀ v ∈ FL_PU, K.eUOf v ∈ K.U ∧ K.yUOf v ∈ P_spec ∧
      ∃ (j' : Fin 256) (cy majv : Bool), K.gOut j' ∈ K.A_NN ∧
        (∀ x : ZMod Secp256k1.n, x ≠ 0 → K.Cmat.eval (encodeSecpPoint (x • Secp256k1.gen)) j' = !(K.majOutOf j') →
          K.P.trace (encodeSecpPoint (x • Secp256k1.gen)) (.gate (K.yUOf v)) = !cy) ∧
        (∀ xb : Fin 513 → Bool, K.P.trace xb (.gate v) = !majv ↔
          (K.P.trace xb (.gate (K.eUOf v)) = !(K.ceUOf v) ∧ K.P.trace xb (.gate (K.yUOf v)) = !cy)) := by
    intro v hv; rcases Finset.mem_sdiff.mp hv with ⟨hvR, hnSU⟩
    rcases Finset.mem_sdiff.mp hvR with ⟨hv0A, hnSSUU⟩
    have hnSS : v ∉ FL_SS := fun h => hnSSUU (Finset.mem_union_left _ h)
    have hnUU : v ∉ FL_UU := fun h => hnSSUU (Finset.mem_union_right _ h)
    obtain ⟨j, a, cu, huL, _, ha1, _, hjev⟩ := K.fl_spec (Finset.mem_filter.mp hv0A).1
    have hsp0 := (K.i0a_spec_canon (Finset.mem_filter.mp hv0A).2).2.2.2.2.2
    set t := andTypeTripleP8 (K.P.lines v).op
    have hLsp := hchild_spec v hv0A (K.leftChild v) t.1 t.2.2 (Or.inl rfl) (i0_ctrl_p8 hsp0).1
    have hRsp := hchild_spec v hv0A (K.rightChild v) t.2.1 t.2.2 (Or.inr rfl) (i0_ctrl_p8 hsp0).2
    have hkill_PS : ∀ (yP yS : Fin s) (cP cS : Bool) (j' : Fin 256),
        K.gOut j' ∈ K.A_NN → yS ∈ K.S_1A → K.majOf yS = !cS →
        (∀ x : ZMod Secp256k1.n, x ≠ 0 → K.Cmat.eval (encodeSecpPoint (x • Secp256k1.gen)) j' = !(K.majOutOf j') →
          K.P.trace (encodeSecpPoint (x • Secp256k1.gen)) (.gate yP) = !cP) →
        (∀ xb : Fin 513 → Bool, K.P.trace xb (.gate v) = !t.2.2 ↔
          (K.P.trace xb (.gate yP) = !cP ∧ K.P.trace xb (.gate yS) = !cS)) → False := by
      intro yP yS cP cS j' hj'NN hyS hmyS hfj' hsp
      have hjj' : j ≠ j' := fun h => by
        have ha := (Finset.mem_filter.mp (Finset.mem_filter.mp hj'NN).1).2; have hl := (Finset.mem_filter.mp huL).2.1
        rw [← h] at ha; unfold isAndTypeB2Op at ha; simp [hl] at ha
      let T : Finset (Fin 513) := {a, K.coordOf yS}
      have hT1 : ∀ d ∈ T, 1 ≤ d.val := fun d hd => by
        simp only [T, Finset.mem_insert, Finset.mem_singleton] at hd
        rcases hd with rfl | rfl; exact ha1; exact (K.i1a_spec (Finset.mem_sdiff.mp hyS).1).1
      have hT3 : T.card ≤ 3 := le_trans (Finset.card_le_two (a := a) (b := K.coordOf yS)) (by decide)
      let f : Fin 513 → Bool := fun d => if d = K.coordOf yS then K.cInOf yS else false
      exact out_finset3_513_cannot_force_output_p8 K.Cmat K.hCmat j j' hjj' T hT1 hT3 (!(K.majOutOf j')) f (xor cu (xor (!t.2.2) (f a)))
        fun x hx hj' hm => by
          have hv_m := (hsp _).mpr ⟨hfj' x hx hj', (K.i1a_ctrl_in (Finset.mem_sdiff.mp hyS).1 _ (by simpa [f] using hm (K.coordOf yS) (by simp [T]))).trans hmyS⟩
          rw [hjev x hx, hv_m, hm a (by simp [T])]
    have hkill_PP : ∀ (j₁' j₂' : Fin 256), K.gOut j₁' ∈ K.A_NN → K.gOut j₂' ∈ K.A_NN →
        (∀ x : ZMod Secp256k1.n, x ≠ 0 → K.Cmat.eval (encodeSecpPoint (x • Secp256k1.gen)) j₁' = !(K.majOutOf j₁') →
          K.P.trace (encodeSecpPoint (x • Secp256k1.gen)) (.gate (K.leftChild v)) = !t.1) →
        (∀ x : ZMod Secp256k1.n, x ≠ 0 → K.Cmat.eval (encodeSecpPoint (x • Secp256k1.gen)) j₂' = !(K.majOutOf j₂') →
          K.P.trace (encodeSecpPoint (x • Secp256k1.gen)) (.gate (K.rightChild v)) = !t.2.1) → False := by
      intro j₁' j₂' h1NN h2NN hf1 hf2
      have hj1 : j ≠ j₁' := fun h => by
        have ha := (Finset.mem_filter.mp (Finset.mem_filter.mp h1NN).1).2; have hl := (Finset.mem_filter.mp huL).2.1
        rw [← h] at ha; unfold isAndTypeB2Op at ha; simp [hl] at ha
      have hj2 : j ≠ j₂' := fun h => by
        have ha := (Finset.mem_filter.mp (Finset.mem_filter.mp h2NN).1).2; have hl := (Finset.mem_filter.mp huL).2.1
        rw [← h] at ha; unfold isAndTypeB2Op at ha; simp [hl] at ha
      by_cases h12 : j₁' = j₂'
      · subst h12
        exact out_coord_cannot_force_output_p8 K.Cmat K.hCmat j j₁' hj1 a ha1 (!(K.majOutOf j₁')) false (xor cu (xor (!t.2.2) false))
          fun x hx hm1 hxa => by rw [hjev x hx, (hsp0 _).mpr ⟨hf1 x hx hm1, hf2 x hx hm1⟩, hxa]
      · exact two_out_coord_cannot_force_output_p8 K.Cmat K.hCmat j j₁' j₂' hj1 hj2 h12 a ha1 (!(K.majOutOf j₁')) (!(K.majOutOf j₂')) false (xor cu (xor (!t.2.2) false))
          fun x hx hm1 hm2 hxa => by rw [hjev x hx, (hsp0 _).mpr ⟨hf1 x hx hm1, hf2 x hx hm2⟩, hxa]
    have hnotU_P : ∀ y ∈ P_spec, y ∉ K.U := fun y hy hU =>
      (Finset.mem_sdiff.mp hU).2 (Finset.mem_union_right _ (Finset.mem_union_right _ (hPspec_sub hy)))
    rcases hLsp with ⟨hLS, hmyL⟩ | ⟨hLP, jL', hjL'NN, hfL⟩ | hLU
    · rcases hRsp with ⟨hRS, _⟩ | ⟨hRP, jR', hjR'NN, hfR⟩ | hRU
      · exact absurd (Finset.mem_filter.mpr ⟨hv0A, hLS, hRS⟩) hnSS
      · exact absurd (hkill_PS (K.rightChild v) (K.leftChild v) t.2.1 t.1 jR' hjR'NN hLS hmyL hfR fun xb => (hsp0 xb).trans and_comm) False.elim
      · exfalso
        have hLnU : K.leftChild v ∉ K.U := fun hU => by
          have h1A := (Finset.mem_sdiff.mp hLS).1; have ha := (Finset.mem_filter.mp h1A).2.2; have c1 := (Finset.mem_filter.mp h1A).2.1
          rcases Finset.mem_union.mp (Finset.mem_sdiff.mp hU).1 with h1L | h0
          · unfold isAndTypeB2Op at ha; simp [(Finset.mem_filter.mp h1L).2.2] at ha
          · have c0' := (Finset.mem_filter.mp h0).2; omega
        exact hnSU (Finset.mem_filter.mpr ⟨hvR, by simp [yUOf, hLnU, hLS]⟩)
    · rcases hRsp with ⟨hRS, hmyR⟩ | ⟨hRP, jR', hjR'NN, hfR⟩ | hRU
      · exact absurd (hkill_PS (K.leftChild v) (K.rightChild v) t.1 t.2.1 jL' hjL'NN hRS hmyR hfL hsp0) False.elim
      · exact absurd (hkill_PP jL' jR' hjL'NN hjR'NN hfL hfR) False.elim
      · have hLnU := hnotU_P _ hLP
        refine ⟨by simp [eUOf, hLnU, hRU], by simp [yUOf, hLnU, hLP], jL', t.1, t.2.2, hjL'NN,
          by simp only [yUOf, hLnU, ↓reduceIte]; exact hfL, fun xb => by
            simp only [eUOf, yUOf, ceUOf, hLnU, ↓reduceIte]; exact (hsp0 xb).trans and_comm⟩
    · rcases hRsp with ⟨hRS, _⟩ | ⟨hRP, jR', hjR'NN, hfR⟩ | hRU
      · exact absurd (Finset.mem_filter.mpr ⟨hvR, by simp [yUOf, hLU, hRS]⟩) hnSU
      · refine ⟨by simp [eUOf, hLU], by simp [yUOf, hLU, hRP], jR', t.2.1, t.2.2, hjR'NN,
          by simp only [yUOf, hLU, ↓reduceIte]; exact hfR, fun xb => by
            simp only [eUOf, yUOf, ceUOf, hLU, ↓reduceIte]; exact hsp0 xb⟩
      · exact absurd (Finset.mem_filter.mpr ⟨hv0A, hLU, hRU⟩) hnUU
  -- 3a. FL_SS.card ≤ K.P_opp.card:
  have hSS_le : FL_SS.card ≤ K.P_opp.card := by
    have hSS_opp : ∀ v ∈ FL_SS, minMaxPairP8 (K.leftChild v) (K.rightChild v) ∈ K.P_opp ∧
        ∀ xb : Fin 513 → Bool, K.P.trace xb (.gate v) = !(andTypeTripleP8 (K.P.lines v).op).2.2 ↔
          (K.P.trace xb (.gate (K.leftChild v)) = K.majOf (K.leftChild v) ∧
           K.P.trace xb (.gate (K.rightChild v)) = K.majOf (K.rightChild v)) := by
      intro v hv; rcases Finset.mem_filter.mp hv with ⟨hv0A, hLS, hRS⟩
      obtain ⟨j, a, cu, _, _, ha1, _, hjev⟩ := K.fl_spec (Finset.mem_filter.mp hv0A).1
      have hsp0 := (K.i0a_spec_canon (Finset.mem_filter.mp hv0A).2).2.2.2.2.2
      have hneLR := (K.i0a_spec (Finset.mem_filter.mp hv0A).2).2.2.1
      set t := andTypeTripleP8 (K.P.lines v).op
      have hL1A := (Finset.mem_sdiff.mp hLS).1; have hR1A := (Finset.mem_sdiff.mp hRS).1
      have hmyL : K.majOf (K.leftChild v) = !t.1 := by
        rcases hchild_spec v hv0A (K.leftChild v) t.1 t.2.2 (Or.inl rfl) (i0_ctrl_p8 hsp0).1 with ⟨_, h⟩ | ⟨hP, _⟩ | hU
        · exact h
        · exfalso; have hN := (Finset.mem_sdiff.mp (K.c5_pnn.2.2.1 (hPspec_sub hP))).1
          rcases Finset.mem_union.mp hN with h1L | h0
          · have ha := (Finset.mem_filter.mp hL1A).2.2; unfold isAndTypeB2Op at ha; simp [(Finset.mem_filter.mp h1L).2.2] at ha
          · have c1 := (Finset.mem_filter.mp hL1A).2.1; have c0' := (Finset.mem_filter.mp h0).2; omega
        · exfalso; rcases Finset.mem_union.mp (Finset.mem_sdiff.mp hU).1 with h1L | h0
          · have ha := (Finset.mem_filter.mp hL1A).2.2; unfold isAndTypeB2Op at ha; simp [(Finset.mem_filter.mp h1L).2.2] at ha
          · have c1 := (Finset.mem_filter.mp hL1A).2.1; have c0' := (Finset.mem_filter.mp h0).2; omega
      have hmyR : K.majOf (K.rightChild v) = !t.2.1 := by
        rcases hchild_spec v hv0A (K.rightChild v) t.2.1 t.2.2 (Or.inr rfl) (i0_ctrl_p8 hsp0).2 with ⟨_, h⟩ | ⟨hP, _⟩ | hU
        · exact h
        · exfalso; have hN := (Finset.mem_sdiff.mp (K.c5_pnn.2.2.1 (hPspec_sub hP))).1
          rcases Finset.mem_union.mp hN with h1L | h0
          · have ha := (Finset.mem_filter.mp hR1A).2.2; unfold isAndTypeB2Op at ha; simp [(Finset.mem_filter.mp h1L).2.2] at ha
          · have c1 := (Finset.mem_filter.mp hR1A).2.1; have c0' := (Finset.mem_filter.mp h0).2; omega
        · exfalso; rcases Finset.mem_union.mp (Finset.mem_sdiff.mp hU).1 with h1L | h0
          · have ha := (Finset.mem_filter.mp hR1A).2.2; unfold isAndTypeB2Op at ha; simp [(Finset.mem_filter.mp h1L).2.2] at ha
          · have c1 := (Finset.mem_filter.mp hR1A).2.1; have c0' := (Finset.mem_filter.mp h0).2; omega
      have hceq : K.coordOf (K.leftChild v) = K.coordOf (K.rightChild v) := by
        by_contra hnc
        let T : Finset (Fin 513) := {a, K.coordOf (K.leftChild v), K.coordOf (K.rightChild v)}
        have hT1 : ∀ d ∈ T, 1 ≤ d.val := fun d hd => by
          simp only [T, Finset.mem_insert, Finset.mem_singleton] at hd
          rcases hd with rfl | rfl | rfl; exact ha1; exact (K.i1a_spec hL1A).1; exact (K.i1a_spec hR1A).1
        have hT4 : T.card ≤ 4 := le_trans (Finset.card_insert_le _ _) (by have := Finset.card_le_two (a := K.coordOf (K.leftChild v)) (b := K.coordOf (K.rightChild v)); omega)
        let f : Fin 513 → Bool := fun d => if d = K.coordOf (K.leftChild v) then K.cInOf (K.leftChild v) else if d = K.coordOf (K.rightChild v) then K.cInOf (K.rightChild v) else false
        exact finset4_513_cannot_force_output_p8 K.Cmat K.hCmat j T hT1 hT4 f (xor cu (xor (!t.2.2) (f a))) fun x hx hm => by
          have hvL := (K.i1a_ctrl_in hL1A _ (by simpa [f] using hm (K.coordOf (K.leftChild v)) (by simp [T]))).trans hmyL
          have hvR := (K.i1a_ctrl_in hR1A _ (by simpa [f, Ne.symm hnc] using hm (K.coordOf (K.rightChild v)) (by simp [T]))).trans hmyR
          rw [hjev x hx, (hsp0 _).mpr ⟨hvL, hvR⟩, hm a (by simp [T])]
      have hpeq : K.cInOf (K.leftChild v) = !(K.cInOf (K.rightChild v)) := by
        apply bool_eq_not_of_ne_p8; intro hp
        let T : Finset (Fin 513) := {a, K.coordOf (K.leftChild v)}
        have hT1 : ∀ d ∈ T, 1 ≤ d.val := fun d hd => by
          simp only [T, Finset.mem_insert, Finset.mem_singleton] at hd; rcases hd with rfl | rfl; exact ha1; exact (K.i1a_spec hL1A).1
        have hT4 : T.card ≤ 4 := le_trans (Finset.card_le_two (a := a) (b := K.coordOf (K.leftChild v))) (by decide)
        let f : Fin 513 → Bool := fun d => if d = K.coordOf (K.leftChild v) then K.cInOf (K.leftChild v) else false
        exact finset4_513_cannot_force_output_p8 K.Cmat K.hCmat j T hT1 hT4 f (xor cu (xor (!t.2.2) (f a))) fun x hx hm => by
          have hxL : encodeSecpPoint (x • Secp256k1.gen) (K.coordOf (K.leftChild v)) = K.cInOf (K.leftChild v) := by
            simpa [f] using hm (K.coordOf (K.leftChild v)) (by simp [T])
          have hvL := (K.i1a_ctrl_in hL1A _ hxL).trans hmyL
          have hvR := (K.i1a_ctrl_in hR1A _ (by rw [← hceq, ← hp]; exact hxL)).trans hmyR
          rw [hjev x hx, (hsp0 _).mpr ⟨hvL, hvR⟩, hm a (by simp [T])]
      have hmemP : minMaxPairP8 (K.leftChild v) (K.rightChild v) ∈ K.P_opp := by
        have hne_p : K.cInOf (K.leftChild v) ≠ K.cInOf (K.rightChild v) := by
          rw [hpeq]; cases K.cInOf (K.rightChild v) <;> decide
        refine Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ?_, minMaxPairP8_lt hneLR, ?_, ?_⟩
        · unfold minMaxPairP8; split_ifs <;> exact ⟨‹_›, ‹_›⟩
        · unfold minMaxPairP8; split_ifs; exact hceq; exact hceq.symm
        · unfold minMaxPairP8; split_ifs; exact hne_p; exact Ne.symm hne_p
      refine ⟨hmemP, fun xb => by rw [← hmyL, ← hmyR] at hsp0; exact hsp0 xb⟩
    refine Finset.card_le_card_of_injOn (fun v => minMaxPairP8 (K.leftChild v) (K.rightChild v)) (fun v hv => (hSS_opp v hv).1) ?_
    intro v₁ hv₁ v₂ hv₂ heq; by_contra hne
    have h1 := (hSS_opp v₁ hv₁).2; have h2 := (hSS_opp v₂ hv₂).2
    refine absurd ?_ (hno_same_min v₁ v₂ (andTypeTripleP8 (K.P.lines v₁).op).2.2 (andTypeTripleP8 (K.P.lines v₂).op).2.2
      (Finset.mem_filter.mp hv₁).1 (Finset.mem_filter.mp hv₂).1 hne)
    intro xb; rw [h1 xb, h2 xb]
    rcases minMaxPairP8_eq_iff heq with ⟨hLL, hRR⟩ | ⟨hLR, hRL⟩
    · rw [hLL, hRR]
    · rw [hLR, hRL]; exact and_comm
  -- 3b. FL_UU.card ≤ U*(U-1)/2:
  have hUU_le : FL_UU.card ≤ K.U.card * (K.U.card - 1) / 2 := by
    let P_U := (K.U ×ˢ K.U).filter fun p => p.1 < p.2
    have hPU_card : P_U.card = K.U.card * (K.U.card - 1) / 2 := fin_lt_pairs_card_p8 K.U
    rw [← hPU_card]
    refine Finset.card_le_card_of_injOn (fun v => minMaxPairP8 (K.leftChild v) (K.rightChild v)) (fun v hv => by
      rcases Finset.mem_filter.mp hv with ⟨hv0A, hLU, hRU⟩
      exact minMaxPairP8_mem hLU hRU (K.i0a_spec (Finset.mem_filter.mp hv0A).2).2.2.1) ?_
    intro v₁ hv₁ v₂ hv₂ heq; by_contra hne
    have hv₁0A := (Finset.mem_filter.mp hv₁).1; have hv₂0A := (Finset.mem_filter.mp hv₂).1
    have hsp1 := (K.i0a_spec_canon (Finset.mem_filter.mp hv₁0A).2).2.2.2.2.2
    have hsp2 := (K.i0a_spec_canon (Finset.mem_filter.mp hv₂0A).2).2.2.2.2.2
    set t1 := andTypeTripleP8 (K.P.lines v₁).op; set t2 := andTypeTripleP8 (K.P.lines v₂).op
    rcases minMaxPairP8_eq_iff heq with ⟨hLL, hRR⟩ | ⟨hLR, hRL⟩
    · by_cases hc1 : t1.1 = t2.1
      · by_cases hc2 : t1.2.1 = t2.2.1
        · exact hno_same_min v₁ v₂ t1.2.2 t2.2.2 hv₁0A hv₂0A hne fun xb => by rw [hsp1 xb, hsp2 xb, hLL, hRR, hc1, hc2]
        · exact hno_opp_shared v₁ v₂ (K.rightChild v₁) t1.2.1 t2.2.1 t1.2.2 t2.2.2 hv₁0A hv₂0A hne hc2
            (fun xb h => ((hsp1 xb).mp h).2) (fun xb h => (i0_ctrl_p8 hsp2).2 xb (by rwa [← hRR]))
      · exact hno_opp_shared v₁ v₂ (K.leftChild v₁) t1.1 t2.1 t1.2.2 t2.2.2 hv₁0A hv₂0A hne hc1
          (fun xb h => ((hsp1 xb).mp h).1) (fun xb h => (i0_ctrl_p8 hsp2).1 xb (by rwa [← hLL]))
    · by_cases hc1 : t1.1 = t2.2.1
      · by_cases hc2 : t1.2.1 = t2.1
        · exact hno_same_min v₁ v₂ t1.2.2 t2.2.2 hv₁0A hv₂0A hne fun xb => by rw [hsp1 xb, hsp2 xb, hLR, hRL, hc1, hc2]; exact and_comm
        · exact hno_opp_shared v₁ v₂ (K.rightChild v₁) t1.2.1 t2.1 t1.2.2 t2.2.2 hv₁0A hv₂0A hne hc2
            (fun xb h => ((hsp1 xb).mp h).2) (fun xb h => (i0_ctrl_p8 hsp2).1 xb (by rwa [← hRL]))
      · exact hno_opp_shared v₁ v₂ (K.leftChild v₁) t1.1 t2.2.1 t1.2.2 t2.2.2 hv₁0A hv₂0A hne hc1
          (fun xb h => ((hsp1 xb).mp h).1) (fun xb h => (i0_ctrl_p8 hsp2).2 xb (by rwa [← hLR]))
  -- 3c. FL_SU.card ≤ U.card:
  have hSU_le : FL_SU.card ≤ K.U.card := by
    have hSU_spec : ∀ v ∈ FL_SU, K.eUOf v ∈ K.U ∧ K.yUOf v ∈ K.S_1A ∧
        ∀ xb : Fin 513 → Bool, K.P.trace xb (.gate v) = !(andTypeTripleP8 (K.P.lines v).op).2.2 ↔
          (K.P.trace xb (.gate (K.eUOf v)) = !(K.ceUOf v) ∧ K.P.trace xb (.gate (K.yUOf v)) = K.majOf (K.yUOf v)) := by
      intro v hv; rcases Finset.mem_filter.mp hv with ⟨hvR, hyS⟩
      rcases Finset.mem_sdiff.mp hvR with ⟨hv0A, hnSSUU⟩
      have hnSS : v ∉ FL_SS := fun h => hnSSUU (Finset.mem_union_left _ h)
      have hsp0 := (K.i0a_spec_canon (Finset.mem_filter.mp hv0A).2).2.2.2.2.2
      set t := andTypeTripleP8 (K.P.lines v).op
      have hnotU_S : ∀ y ∈ K.S_1A, y ∉ K.U := fun y hy hU => by
        have h1A := (Finset.mem_sdiff.mp hy).1; have ha := (Finset.mem_filter.mp h1A).2.2; have c1 := (Finset.mem_filter.mp h1A).2.1
        rcases Finset.mem_union.mp (Finset.mem_sdiff.mp hU).1 with h1L | h0
        · unfold isAndTypeB2Op at ha; simp [(Finset.mem_filter.mp h1L).2.2] at ha
        · have c0' := (Finset.mem_filter.mp h0).2; omega
      by_cases hLU : K.leftChild v ∈ K.U
      · simp only [yUOf, hLU, ↓reduceIte] at hyS
        have hmyR : K.majOf (K.rightChild v) = !t.2.1 := by
          rcases hchild_spec v hv0A (K.rightChild v) t.2.1 t.2.2 (Or.inr rfl) (i0_ctrl_p8 hsp0).2 with ⟨_, h⟩ | ⟨hP, _⟩ | hU
          · exact h
          · exfalso; have h1A := (Finset.mem_sdiff.mp hyS).1
            rcases Finset.mem_union.mp (Finset.mem_sdiff.mp (K.c5_pnn.2.2.1 (hPspec_sub hP))).1 with h1L | h0
            · have ha := (Finset.mem_filter.mp h1A).2.2; unfold isAndTypeB2Op at ha; simp [(Finset.mem_filter.mp h1L).2.2] at ha
            · have c1 := (Finset.mem_filter.mp h1A).2.1; have c0' := (Finset.mem_filter.mp h0).2; omega
          · exact absurd hU (hnotU_S _ hyS)
        refine ⟨by simp [eUOf, hLU], by simp [yUOf, hLU, hyS], fun xb => ?_⟩
        simp only [eUOf, yUOf, ceUOf, hLU, ↓reduceIte]; rw [hmyR]; exact hsp0 xb
      · simp only [yUOf, hLU, ↓reduceIte] at hyS
        have hRU : K.rightChild v ∈ K.U := by
          rcases hchild_spec v hv0A (K.rightChild v) t.2.1 t.2.2 (Or.inr rfl) (i0_ctrl_p8 hsp0).2 with ⟨hRS, _⟩ | ⟨_, jR', hjR'NN, hfR⟩ | hRU
          · exact absurd (Finset.mem_filter.mpr ⟨hv0A, hyS, hRS⟩) hnSS
          · exfalso
            obtain ⟨j, a, cu, huL, _, ha1, _, hjev⟩ := K.fl_spec (Finset.mem_filter.mp hv0A).1
            have hmyL : K.majOf (K.leftChild v) = !t.1 := by
              rcases hchild_spec v hv0A (K.leftChild v) t.1 t.2.2 (Or.inl rfl) (i0_ctrl_p8 hsp0).1 with ⟨_, h⟩ | ⟨hP, _⟩ | hU
              · exact h
              · exfalso; have h1A := (Finset.mem_sdiff.mp hyS).1
                rcases Finset.mem_union.mp (Finset.mem_sdiff.mp (K.c5_pnn.2.2.1 (hPspec_sub hP))).1 with h1L | h0
                · have ha := (Finset.mem_filter.mp h1A).2.2; unfold isAndTypeB2Op at ha; simp [(Finset.mem_filter.mp h1L).2.2] at ha
                · have c1 := (Finset.mem_filter.mp h1A).2.1; have c0' := (Finset.mem_filter.mp h0).2; omega
              · exact absurd hU hLU
            have hjj' : j ≠ jR' := fun h => by
              have ha := (Finset.mem_filter.mp (Finset.mem_filter.mp hjR'NN).1).2; have hl := (Finset.mem_filter.mp huL).2.1
              rw [← h] at ha; unfold isAndTypeB2Op at ha; simp [hl] at ha
            let T : Finset (Fin 513) := {a, K.coordOf (K.leftChild v)}
            have hT1 : ∀ d ∈ T, 1 ≤ d.val := fun d hd => by
              simp only [T, Finset.mem_insert, Finset.mem_singleton] at hd
              rcases hd with rfl | rfl; exact ha1; exact (K.i1a_spec (Finset.mem_sdiff.mp hyS).1).1
            have hT3 : T.card ≤ 3 := le_trans (Finset.card_le_two (a := a) (b := K.coordOf (K.leftChild v))) (by decide)
            let f : Fin 513 → Bool := fun d => if d = K.coordOf (K.leftChild v) then K.cInOf (K.leftChild v) else false
            exact out_finset3_513_cannot_force_output_p8 K.Cmat K.hCmat j jR' hjj' T hT1 hT3 (!(K.majOutOf jR')) f (xor cu (xor (!t.2.2) (f a)))
              fun x hx hj' hm => by
                have hv_m := (hsp0 _).mpr ⟨(K.i1a_ctrl_in (Finset.mem_sdiff.mp hyS).1 _ (by simpa [f] using hm (K.coordOf (K.leftChild v)) (by simp [T]))).trans hmyL, hfR x hx hj'⟩
                rw [hjev x hx, hv_m, hm a (by simp [T])]
          · exact hRU
        have hmyL : K.majOf (K.leftChild v) = !t.1 := by
          rcases hchild_spec v hv0A (K.leftChild v) t.1 t.2.2 (Or.inl rfl) (i0_ctrl_p8 hsp0).1 with ⟨_, h⟩ | ⟨hP, _⟩ | hU
          · exact h
          · exfalso; have h1A := (Finset.mem_sdiff.mp hyS).1
            rcases Finset.mem_union.mp (Finset.mem_sdiff.mp (K.c5_pnn.2.2.1 (hPspec_sub hP))).1 with h1L | h0
            · have ha := (Finset.mem_filter.mp h1A).2.2; unfold isAndTypeB2Op at ha; simp [(Finset.mem_filter.mp h1L).2.2] at ha
            · have c1 := (Finset.mem_filter.mp h1A).2.1; have c0' := (Finset.mem_filter.mp h0).2; omega
          · exact absurd hU hLU
        refine ⟨by simp [eUOf, hLU, hRU], by simp [yUOf, hLU, hyS], fun xb => ?_⟩
        simp only [eUOf, yUOf, ceUOf, hLU, ↓reduceIte]; rw [hmyL]; exact (hsp0 xb).trans and_comm
    refine Finset.card_le_card_of_injOn K.eUOf (fun v hv => (hSU_spec v hv).1) ?_
    intro v₁ hv₁ v₂ hv₂ heq; by_contra hne
    have hv₁0A := (Finset.mem_sdiff.mp (Finset.mem_filter.mp hv₁).1).1
    have hv₂0A := (Finset.mem_sdiff.mp (Finset.mem_filter.mp hv₂).1).1
    have h1 := hSU_spec v₁ hv₁; have h2 := hSU_spec v₂ hv₂
    set m₁ := (andTypeTripleP8 (K.P.lines v₁).op).2.2
    set m₂ := (andTypeTripleP8 (K.P.lines v₂).op).2.2
    by_cases hce : K.ceUOf v₁ = K.ceUOf v₂
    · obtain ⟨j₁, a₁, cu₁, _, hlm₁, ha1, _, hev₁⟩ := K.fl_spec (Finset.mem_filter.mp hv₁0A).1
      obtain ⟨j₂, a₂, cu₂, _, hlm₂, ha2, _, hev₂⟩ := K.fl_spec (Finset.mem_filter.mp hv₂0A).1
      have hjne : j₁ ≠ j₂ := fun h => hne (by rw [← hlm₁, ← hlm₂, h])
      have hy₂1A := (Finset.mem_sdiff.mp h2.2.1).1
      let T : Finset (Fin 513) := {a₁, a₂, K.coordOf (K.yUOf v₂)}
      have hT1 : ∀ d ∈ T, 1 ≤ d.val := fun d hd => by
        simp only [T, Finset.mem_insert, Finset.mem_singleton] at hd
        rcases hd with rfl | rfl | rfl; exact ha1; exact ha2; exact (K.i1a_spec hy₂1A).1
      have hT3 : T.card ≤ 3 := le_trans (Finset.card_insert_le _ _) (by have := Finset.card_le_two (a := a₂) (b := K.coordOf (K.yUOf v₂)); omega)
      let f : Fin 513 → Bool := fun d => if d = K.coordOf (K.yUOf v₂) then K.cInOf (K.yUOf v₂) else false
      exact out_finset3_513_cannot_force_output_p8 K.Cmat K.hCmat j₂ j₁ (Ne.symm hjne) T hT1 hT3 (xor cu₁ (xor (!m₁) (f a₁))) f (xor cu₂ (xor (!m₂) (f a₂)))
        fun x hx hj1 hm => by
          have hv1 := hev₁ x hx; rw [hj1, hm a₁ (by simp [T])] at hv1
          have hvm1 : K.P.trace (encodeSecpPoint (x • Secp256k1.gen)) (.gate v₁) = !m₁ := by
            have hs := xor_solve_p8 hv1; rw [hs]; generalize f a₁ = fa1; cases cu₁ <;> cases m₁ <;> cases fa1 <;> decide
          have hev_e : K.P.trace (encodeSecpPoint (x • Secp256k1.gen)) (.gate (K.eUOf v₂)) = !(K.ceUOf v₂) := by
            rw [← heq, ← hce]; exact ((h1.2.2 _).mp hvm1).1
          have hyv2 := K.i1a_ctrl_in hy₂1A _ (by simpa [f] using hm (K.coordOf (K.yUOf v₂)) (by simp [T]))
          have hvm2 := (h2.2.2 _).mpr ⟨hev_e, hyv2⟩
          rw [hev₂ x hx, hvm2, hm a₂ (by simp [T])]
    · exact hno_opp_shared v₁ v₂ (K.eUOf v₁) (K.ceUOf v₁) (K.ceUOf v₂) m₁ m₂ hv₁0A hv₂0A hne hce
        (fun xb h => ((h1.2.2 xb).mp h).1) (fun xb h => by
          by_contra hnm; have h' := ((h2.2.2 xb).mp (bool_eq_not_of_ne_p8 hnm)).1
          rw [← heq, h] at h'; generalize K.ceUOf v₂ = ce at h'; cases ce <;> cases h')
  -- 3d. FL_PU.card ≤ P_spec.card * U.card:
  have hPU_le : FL_PU.card ≤ P_spec.card * K.U.card := by
    have hle := Finset.card_le_card_of_injOn (fun v => (K.yUOf v, K.eUOf v))
      (fun v hv => Finset.mem_product.mpr ⟨(hPU_spec v hv).2.1, (hPU_spec v hv).1⟩) (by
        intro v₁ hv₁ v₂ hv₂ heq; by_contra hne
        have hv₁0A := (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp hv₁).1).1
        have hv₂0A := (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp hv₂).1).1
        obtain ⟨_, _, j₁', cy₁, m₁, hj1NN, hf₁', hsp₁⟩ := hPU_spec v₁ hv₁
        obtain ⟨_, _, _, cy₂, m₂, _, _, hsp₂⟩ := hPU_spec v₂ hv₂
        have hy_eq : K.yUOf v₁ = K.yUOf v₂ := congrArg Prod.fst heq
        have he_eq : K.eUOf v₁ = K.eUOf v₂ := congrArg Prod.snd heq
        by_cases hcy : cy₁ = cy₂
        · by_cases hce : K.ceUOf v₁ = K.ceUOf v₂
          · exact hno_same_min v₁ v₂ m₁ m₂ hv₁0A hv₂0A hne fun xb => by rw [hsp₁ xb, hsp₂ xb, he_eq, hy_eq, hce, hcy]
          · exact hno_opp_shared v₁ v₂ (K.eUOf v₁) (K.ceUOf v₁) (K.ceUOf v₂) m₁ m₂ hv₁0A hv₂0A hne hce
              (fun xb h => ((hsp₁ xb).mp h).1) (fun xb h => by
                by_contra hnm; have h' := ((hsp₂ xb).mp (bool_eq_not_of_ne_p8 hnm)).1
                rw [← he_eq, h] at h'; generalize K.ceUOf v₂ = ce at h'; cases ce <;> cases h')
        · -- cy₁ ≠ cy₂: j₁' forces y = !cy₁ = cy₂ → v₂ = m₂ → k_{j₂} forced!
          have hnot : (!cy₁) = cy₂ := (bool_eq_not_of_ne_p8 (Ne.symm hcy)).symm
          obtain ⟨j₂, a₂, cu₂, hu2L, _, ha2, _, hev₂⟩ := K.fl_spec (Finset.mem_filter.mp hv₂0A).1
          have hj21' : j₂ ≠ j₁' := fun h => by
            have ha := (Finset.mem_filter.mp (Finset.mem_filter.mp hj1NN).1).2; have hl := (Finset.mem_filter.mp hu2L).2.1
            rw [← h] at ha; unfold isAndTypeB2Op at ha; simp [hl] at ha
          exact out_coord_cannot_force_output_p8 K.Cmat K.hCmat j₂ j₁' hj21' a₂ ha2 (!(K.majOutOf j₁')) false (xor cu₂ (xor m₂ false))
            fun x hx hm1' hxa => by
              have hyv : K.P.trace (encodeSecpPoint (x • Secp256k1.gen)) (.gate (K.yUOf v₂)) = cy₂ := by
                rw [← hy_eq]; exact (hf₁' x hx hm1').trans hnot
              have hvm2 : K.P.trace (encodeSecpPoint (x • Secp256k1.gen)) (.gate v₂) = m₂ := by
                by_contra hnm; have h' := ((hsp₂ _).mp (bool_eq_not_of_ne_p8 hnm)).2
                rw [hyv] at h'; cases cy₂ <;> cases h'
              rw [hev₂ x hx, hvm2, hxa])
    rwa [Finset.card_product] at hle
  have hPU_le' : FL_PU.card ≤ (2 * K.E_iso.card + K.H.card) * K.U.card :=
    le_trans hPU_le (Nat.mul_le_mul_right _ hPspec_card)
  have hpo := K.s_coll_bounds.2.2.2
  omega

private theorem part3_arith_contra_p8 (R1 K1 K2 U I0L : ℕ)
    (hsum : R1 + K1 + K2 + U + I0L ≤ 6) :
    let all_r := R1 * (R1 + 1) / 2
    let opp_r := if R1 = 0 then 0 else ((R1 + 1) / 2) * ((R1 + 2) / 2)
    let z4_l00 := if R1 = 0 then U * (U - 1) / 2 + K2 else U * (U - 1)
    let amm := 2 * R1 + U
    let amn_no_z4 := I0L + (U + 2 * R1) + (2 * R1 + all_r + opp_r + 4 * U + 2 * R1 * U)
    let ann_no_l00 := K1 + I0L + U + (opp_r + 2 * K2 + 2 * U)
    let fl := I0L + 2 * U + opp_r + U * (U - 1) / 2 + (2 * K1 + K2) * U
    let lpb := R1 + 2 * U
    amm + 2 * (amn_no_z4 + ann_no_l00 + z4_l00) + K1 + K2 + 2 * fl + U + 6 + lpb < 256 := by
  have hR1 : R1 ≤ 6 := by omega
  have hU : U ≤ 6 := by omega
  dsimp only
  interval_cases R1 <;> interval_cases U <;> first | omega | (norm_num; omega)

private theorem part3_ge_516 {s : ℕ} (K : P8Ctx s) (e : ℕ)
    (hnl : 256 ≤ K.P.nonlinearGateCount + e) :
    516 ≤ s + e := by
  by_contra hlt
  obtain ⟨hs256, hI_card, _, _, hI_decomp, hnl_eq, hc1⟩ := K.c1_slack
  have hIe_le : K.I.card + e ≤ 259 := by omega
  have hFL_eq := K.lmixChild_inj.2
  have hsum6 : K.R_1 + K.E_iso.card + K.H.card + K.U.card + K.I_2L.card + K.I_0L.card ≤ 6 := by omega
  have hI2L_le : K.I_2L.card ≤ 6 := by omega
  have hcut := K.full_entropy_cut
  have hAMM := K.amm_bound
  have hAMN_0A := K.amn_0a_bound
  have hAMN_1L := K.full_amn_1l_bound
  have hANN_0A := K.ann_0a_bound
  have hANN_1L := K.full_ann_hi_1l_bound
  have hZ4L00 := K.z4_l00_bound
  have hFL := K.full_fl_bound
  have hLPB := K.full_lpb_bound
  have hAMN_split : K.A_MN.card ≤ K.I_0L.card + (K.A_MN.filter fun u => K.zMN u ∈ K.I_1L).card + (K.A_MN_0A \ K.Z_4).card + K.Z_4.card := by
    let A0L := K.A_MN.filter fun u => K.zMN u ∈ K.I_0L
    let A1L := K.A_MN.filter fun u => K.zMN u ∈ K.I_1L
    have hA0L_le : A0L.card ≤ K.I_0L.card := Finset.card_le_card_of_injOn K.zMN (fun u hu => (Finset.mem_filter.mp hu).2)
      (fun u₁ hu₁ u₂ hu₂ heq => K.zMN_inj (Finset.mem_filter.mp hu₁).1 (Finset.mem_filter.mp hu₂).1 heq)
    have hsub : K.A_MN ⊆ A0L ∪ A1L ∪ K.A_MN_0A := fun u hu => by
      have hz := (Finset.mem_sdiff.mp (K.c5_pnn.2.1 (Finset.mem_image_of_mem K.zMN hu))).1
      rcases Finset.mem_union.mp hz with h1L | h0
      · exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hu, h1L⟩))
      · rcases Finset.mem_filter.mp h0 with ⟨hI, hc0⟩
        rcases (isEssentialB2Op_iff_linear_or_andType _).mp (K.hnorm _).2 with hlin | hand
        · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hu, Finset.mem_filter.mpr ⟨hI, hc0, hlin⟩⟩))
        · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hu, Finset.mem_filter.mpr ⟨hI, hc0, hand⟩⟩)
    have h0 := Finset.card_le_card hsub
    have h1 := Finset.card_union_le (A0L ∪ A1L) K.A_MN_0A
    have h2 := Finset.card_union_le A0L A1L
    have h3 : (K.A_MN_0A \ K.Z_4).card + K.Z_4.card = K.A_MN_0A.card := Finset.card_sdiff_add_card_eq_card (Finset.filter_subset _ K.A_MN_0A)
    have hA1L_eq : A1L.card = (K.A_MN.filter fun u => K.zMN u ∈ K.I_1L).card := rfl
    omega
  have hANN_hi_split : K.A_NN_hi.card ≤ K.I_0L.card + (K.A_NN_hi.filter fun u => K.leafNN u ∈ K.I_1L).card + (K.A_NN_hi_0A \ K.L_00).card + K.L_00.card := by
    let H0L := K.A_NN_hi.filter fun u => K.leafNN u ∈ K.I_0L
    let H1L := K.A_NN_hi.filter fun u => K.leafNN u ∈ K.I_1L
    have hH0L_le : H0L.card ≤ K.I_0L.card := Finset.card_le_card_of_injOn K.leafNN (fun u hu => (Finset.mem_filter.mp hu).2)
      (fun u₁ hu₁ u₂ hu₂ heq => K.ann_hi_leaf_inj (Finset.mem_filter.mp hu₁).1 (Finset.mem_filter.mp hu₂).1 heq)
    have hsub : K.A_NN_hi ⊆ H0L ∪ H1L ∪ K.A_NN_hi_0A := fun u hu => by
      have hz := (Finset.mem_sdiff.mp (K.c5_pnn.2.2.1 (K.ann_hi_spec hu).2.1)).1
      rcases Finset.mem_union.mp hz with h1L | h0
      · exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hu, h1L⟩))
      · rcases Finset.mem_filter.mp h0 with ⟨hI, hc0⟩
        rcases (isEssentialB2Op_iff_linear_or_andType _).mp (K.hnorm _).2 with hlin | hand
        · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hu, Finset.mem_filter.mpr ⟨hI, hc0, hlin⟩⟩))
        · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hu, Finset.mem_filter.mpr ⟨hI, hc0, hand⟩⟩)
    have h0 := Finset.card_le_card hsub
    have h1 := Finset.card_union_le (H0L ∪ H1L) K.A_NN_hi_0A
    have h2 := Finset.card_union_le H0L H1L
    have h3 : (K.A_NN_hi_0A \ K.L_00).card + K.L_00.card = K.A_NN_hi_0A.card := Finset.card_sdiff_add_card_eq_card (Finset.filter_subset _ K.A_NN_hi_0A)
    have hH1L_eq : H1L.card = (K.A_NN_hi.filter fun u => K.leafNN u ∈ K.I_1L).card := rfl
    omega
  have hANN_eq : K.A_NN_hi.card + K.E_iso.card = K.A_NN.card :=
    Finset.card_sdiff_add_card_eq_card (Finset.filter_subset _ K.A_NN : K.E_iso ⊆ K.A_NN)
  have hlt256 := part3_arith_contra_p8 K.R_1 K.E_iso.card K.H.card K.U.card K.I_0L.card (by omega)
  dsimp only at hlt256
  linarith

end P8Ctx

/-! ## Part 2: New Zero-Linear `B_2` & Raw `U_2` Size Records (`783` Binary / `784` Total, `+3` Past Push #7's `780`/`781`) -/

private theorem b2_exact_allAnd_simplified_ge_783_p8 {s : ℕ}
    (Cmat : B2Circuit 513 256) (hCmat : SolvesSecpExactB2 Cmat)
    (P : B2Program 513 s) (neg : Fin 256 → Bool) (gOut : Fin 256 → Fin s)
    (hO_card : (Finset.univ.image gOut).card = 256)
    (hnorm : ∀ u : Fin s, (P.lines u).left ≠ (P.lines u).right ∧ isEssentialB2Op (P.lines u).op = true)
    (hno0 : ∀ u : Fin s,
      (∀ a, (P.lines u).left = .input a → 1 ≤ a.val) ∧
      (∀ a, (P.lines u).right = .input a → 1 ≤ a.val))
    (hall : ∀ u : Fin s, isAndTypeB2Op (P.lines u).op = true)
    (htrace_out : ∀ (x : ZMod Secp256k1.n), x ≠ 0 → ∀ j : Fin 256,
      P.trace (encodeSecpPoint (x • Secp256k1.gen)) (.gate (gOut j)) =
        xor (neg j) (Cmat.eval (encodeSecpPoint (x • Secp256k1.gen)) j)) :
    783 ≤ s :=
  P8Ctx.part2_ge_783 ⟨Cmat, hCmat, P, neg, gOut, Finset.univ.image gOut, rfl, hO_card, hnorm, hno0, htrace_out⟩ hall

/-- **ALL-AND-TYPE SYMBOLIC `B_2` BREAKTHROUGH (`783 ≤ g`, `+3` Gates Past Push #7's `780`!):**
Every all-AND-type `B2Program 513 g` with symbolic outputs solving Bitcoin's exact 256-bit
`secp256k1` ECDLP has **at least `783` gates**! -/
theorem secp256k1_exact_b2_sym_allAnd_size_ge_783 {g : ℕ} (P : B2Program 513 g)
    (outs : Fin 256 → B2SymWire 513 g) (hP : SolvesSecpExactB2Sym P outs)
    (hall : ∀ u : Fin g, isAndTypeB2Op (P.lines u).op = true) :
    783 ≤ g := by
  obtain ⟨Cmat, hCmat, s, e, Q, neg, gOut, hsz_eq, hO_card, _, hnorm, hno0, htrace_out, _, hallQ⟩ :=
    b2_sym_simplify_p8 P outs hP
  have h783 := b2_exact_allAnd_simplified_ge_783_p8 Cmat hCmat Q neg gOut hO_card hnorm hno0 (hallQ hall) htrace_out
  omega

/-- **ZERO-LINEAR `B_2` BREAKTHROUGH (`783 ≤ C.size`, `+3` Gates Past Push #7's `780`!):**
Every `B2Circuit 513 256` with `C.linearGateCount = 0` solving Bitcoin's exact 256-bit
`secp256k1` ECDLP has **at least `783` gates**! -/
theorem secp256k1_exact_b2_noLinear_size_ge_783 (C : B2Circuit 513 256)
    (hC : SolvesSecpExactB2 C) (hlin0 : C.linearGateCount = 0) :
    783 ≤ C.size := by
  let S := b2SimplifyProgram (idSymInMap 513) C.program
  have hS_le : S.size ≤ C.size := by
    have h := b2SimplifyProgramOv_size_add_eliminated (idSymInMap 513) (fun _ => none) C.program
    change S.size + S.eliminated.card = C.size at h; omega
  have hS_norm := b2SimplifyProgramOv_normalized (idSymInMap 513) (fun _ => none) C.program
  have hS_lin0 : S.program.linearGateCount = 0 := by
    have h := b2SimplifyProgramOv_linear_add_eliminated (idSymInMap 513) (fun _ => none) C.program
    change S.program.linearGateCount + (C.program.linearGates ∩ S.eliminated).card = C.linearGateCount at h
    omega
  have hS_allAnd : ∀ u : Fin S.size, isAndTypeB2Op (S.program.lines u).op = true := by
    intro u
    rcases (isEssentialB2Op_iff_linear_or_andType _).mp (hS_norm u).2 with hlin | hand
    · exfalso
      have hpos : 0 < S.program.linearGateCount :=
        Finset.card_pos.mpr ⟨u, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlin⟩⟩
      omega
    · exact hand
  have hS_sym : SolvesSecpExactB2Sym S.program (fun j => S.env (C.outputs j)) := fun x => by
    have hx := hC x; unfold solvesSecpAtB2 at hx
    have hfun : (fun j => (S.env (C.outputs j)).eval S.program (encodeSecpPoint (x • Secp256k1.gen))) =
        C.eval (encodeSecpPoint (x • Secp256k1.gen)) := by
      funext j
      have hs := b2SimplifyProgramOv_sound (idSymInMap 513) (fun _ => none) C.program
        (encodeSecpPoint (x • Secp256k1.gen)) (fun _ _ h => by cases h) (C.outputs j)
      have hin : (fun i => (idSymInMap 513 i).eval .empty (encodeSecpPoint (x • Secp256k1.gen))) =
          encodeSecpPoint (x • Secp256k1.gen) := by funext i; simp [idSymInMap, B2SymWire.eval]
      rw [hin] at hs; exact hs
    rw [hfun]; exact hx
  exact le_trans (secp256k1_exact_b2_sym_allAnd_size_ge_783 S.program _ hS_sym hS_allAnd) hS_le

/-- **RAW `U_2` BINARY-GATE BREAKTHROUGH (`783 ≤ binaryGateCount C`, `+3` Gates Past Push #7's `780`!):**
Every unrestricted `Cslib` De Morgan `BoolCircuit 513 256` solving Bitcoin's concrete 256-bit
`secp256k1` ECDLP has **at least `783` binary (`AND`/`OR`) gates alone**! -/
theorem secp256k1_exact_u2_binaryGateCount_ge_783 (C : BoolCircuit 513 256)
    (hC : SolvesSecpExact C) :
    783 ≤ binaryGateCount C := by
  let acc := boolProgramToB2Acc C.program
  have hsym : SolvesSecpExactB2Sym acc.program (fun j => acc.env (C.outputs j)) := fun x => by
    have hx := hC x; unfold solvesSecpAt at hx
    have hfun : (fun j => (acc.env (C.outputs j)).eval acc.program (encodeSecpPoint (x • Secp256k1.gen))) =
        evalBool C (encodeSecpPoint (x • Secp256k1.gen)) := by
      funext j; exact boolProgramToB2Acc_sound C.program (encodeSecpPoint (x • Secp256k1.gen)) (C.outputs j)
    rw [hfun]; exact hx
  exact le_trans
    (secp256k1_exact_b2_sym_allAnd_size_ge_783 acc.program _ hsym (boolProgramToB2Acc_allAndType C.program))
    (boolProgramToB2Acc_size_le C.program)

/-- **UNRESTRICTED RAW `U_2` TOTAL-SIZE BREAKTHROUGH (`784 ≤ C.size`, `+3` Gates Past Push #7's `781`!):**
Stacks `783 ≤ binaryGateCount C` with `1 ≤ notGateCount C` via
`binaryGateCount_add_notGateCount_le_size`! -/
theorem secp256k1_exact_u2_size_ge_784 (C : BoolCircuit 513 256) (hC : SolvesSecpExact C) :
    784 ≤ C.size := by
  have hbin := secp256k1_exact_u2_binaryGateCount_ge_783 C hC
  have hnot := secp256k1_exact_u2_notGateCount_ge_1 C hC
  have hsum := binaryGateCount_add_notGateCount_le_size C
  omega

/-! ## Part 3: New Full-`B_2` Size Records (`515` & `516`, `+3` Past Push #7's `513`!) -/

private theorem b2_exact_simplified_ge_516_p8 {s : ℕ}
    (Cmat : B2Circuit 513 256) (hCmat : SolvesSecpExactB2 Cmat)
    (P : B2Program 513 s) (e : ℕ) (neg : Fin 256 → Bool) (gOut : Fin 256 → Fin s)
    (hO_card : (Finset.univ.image gOut).card = 256)
    (hnl : 256 ≤ P.nonlinearGateCount + e)
    (hnorm : ∀ u : Fin s, (P.lines u).left ≠ (P.lines u).right ∧ isEssentialB2Op (P.lines u).op = true)
    (hno0 : ∀ u : Fin s,
      (∀ a, (P.lines u).left = .input a → 1 ≤ a.val) ∧
      (∀ a, (P.lines u).right = .input a → 1 ≤ a.val))
    (htrace_out : ∀ (x : ZMod Secp256k1.n), x ≠ 0 → ∀ j : Fin 256,
      P.trace (encodeSecpPoint (x • Secp256k1.gen)) (.gate (gOut j)) =
        xor (neg j) (Cmat.eval (encodeSecpPoint (x • Secp256k1.gen)) j)) :
    516 ≤ s + e :=
  P8Ctx.part3_ge_516 ⟨Cmat, hCmat, P, neg, gOut, Finset.univ.image gOut, rfl, hO_card, hnorm, hno0, htrace_out⟩ e hnl

/-- **FULL-`B_2` SYMBOLIC BREAKTHROUGH (`516 ≤ g`, `+3` Gates Past Push #7's `513`!):**
Every full-16-gate `B2Program 513 g` with symbolic outputs solving Bitcoin's exact 256-bit
`secp256k1` ECDLP has **at least `516` gates**! -/
theorem secp256k1_exact_b2_sym_size_ge_516 {g : ℕ} (P : B2Program 513 g)
    (outs : Fin 256 → B2SymWire 513 g) (hP : SolvesSecpExactB2Sym P outs) :
    516 ≤ g := by
  obtain ⟨Cmat, hCmat, s, e, Q, neg, gOut, hsz_eq, hO_card, hnl, hnorm, hno0, htrace_out, _, _⟩ :=
    b2_sym_simplify_p8 P outs hP
  have h516 := b2_exact_simplified_ge_516_p8 Cmat hCmat Q e neg gOut hO_card hnl hnorm hno0 htrace_out
  omega

/-- **FULL-`B_2` CIRCUIT BREAKTHROUGH (`516 ≤ C.size`, `+3` Gates Past Push #7's `513`!):**
Every unrestricted full-16-gate `B2Circuit 513 256` (unit-cost `XOR`/`XNOR`, arbitrary depth)
solving Bitcoin's exact 256-bit `secp256k1` ECDLP has **at least `516` gates**! -/
theorem secp256k1_exact_b2_size_ge_516 (C : B2Circuit 513 256) (hC : SolvesSecpExactB2 C) :
    516 ≤ C.size :=
  secp256k1_exact_b2_sym_size_ge_516 C.program (fun j => .wire false (C.outputs j)) fun x => by
    have hx := hC x
    unfold solvesSecpAtB2 B2Circuit.eval at hx
    have hfun : (fun j => (B2SymWire.wire false (C.outputs j)).eval C.program
        (encodeSecpPoint (x • Secp256k1.gen))) =
        fun j => C.program.trace (encodeSecpPoint (x • Secp256k1.gen)) (C.outputs j) := by
      funext j; simp [B2SymWire.eval]
    rw [hfun]; exact hx

/-- **FULL-`B_2` SYMBOLIC `2n + 3` COROLLARY (`515 ≤ g`):** Immediate corollary of
`secp256k1_exact_b2_sym_size_ge_516`. -/
theorem secp256k1_exact_b2_sym_size_ge_515 {g : ℕ} (P : B2Program 513 g)
    (outs : Fin 256 → B2SymWire 513 g) (hP : SolvesSecpExactB2Sym P outs) :
    515 ≤ g :=
  le_trans (by decide : 515 ≤ 516) (secp256k1_exact_b2_sym_size_ge_516 P outs hP)

/-- **FULL-`B_2` CIRCUIT `2n + 3` COROLLARY (`515 ≤ C.size`):** Immediate corollary of
`secp256k1_exact_b2_size_ge_516`. -/
theorem secp256k1_exact_b2_size_ge_515 (C : B2Circuit 513 256) (hC : SolvesSecpExactB2 C) :
    515 ≤ C.size :=
  le_trans (by decide : 515 ≤ 516) (secp256k1_exact_b2_size_ge_516 C hC)

end RhoFloor.ConcreteCircuitPush8
