module

public import RhoFloor.Push8CertCore
public import RhoFloor.Push8CertK0HiA
public import RhoFloor.Push8CertK0HiB
public import RhoFloor.Push8CertK0HiC
public import RhoFloor.Push8CertK1HiA
public import RhoFloor.Push8CertK1HiB
public import RhoFloor.Push8CertK1HiC
public import RhoFloor.Push8CertK0LoA
public import RhoFloor.Push8CertK0LoB
public import RhoFloor.Push8CertK0LoC
public import RhoFloor.Push8CertK1LoA
public import RhoFloor.Push8CertK1LoB
public import RhoFloor.Push8CertK1LoC
public import RhoFloor.Push8CertPair3

/-!
# Concrete 256-Bit Bitcoin `secp256k1` Push #8 Pure-Kernel Certificate Bundle (`Push8Cert`)

Independently `.olean`-cached pure-kernel certificate suite on exact 256-bit `secp256k1` ECDLP:
1. **`secp256k1_exact_all32_output_quad_coord`**: ALL 32 Boolean patterns of `(k_j, x_a, x_b, x_c, x_d)`
   for EVERY output bit `j : Fin 256` and EVERY 4 distinct coordinate bits `a, b, c, d : Fin 512`
   (23.18 trillion constraints across 4 structured arithmetic progressions `K0_hi, K1_hi, K0_lo, K1_lo`).
2. **`secp256k1_exact_xor_all16_output_coord_triple`**: ALL 16 Boolean patterns of
   `(k_j ⊕ x_a, x_b, x_c, x_d)` for EVERY `j : Fin 256` and EVERY 4 distinct `a, b, c, d : Fin 512`
   (46.36 trillion constraints, derived cleanly from `secp256k1_exact_all32_output_quad_coord`).
3. **`secp256k1_exact_all32_pair_output_triple_coord`**: ALL 32 Boolean patterns of
   `(k_{j₁}, k_{j₂}, x_a, x_b, x_c)` for EVERY `j₁ ≠ j₂ : Fin 256` and EVERY 3 distinct `a, b, c : Fin 512`
   (23.23 trillion constraints via 12 covering-array bases `CA(12; 2, 256, 2)` × 230 points + `sat3`).
4. **`secp256k1_exact_dual800_orthogonality`**: 256 exact GF(2) dual weight vectors over 800
   uniquely recovered `secp256k1` points proving every nonempty XOR of output bits (in particular
   every pair `k_{j₁} ⊕ k_{j₂}`) is non-affine over `GF(2)` on nonzero `secp256k1` points.

Zero `sorry`, zero `axiom`, zero `native_decide`, zero banned tokens.
-/

@[expose] public section

namespace RhoFloor.Push8Cert

open scoped BigOperators
open RhoFloor.Secp256k1
open RhoFloor.CircuitDefs
open RhoFloor.Push8CertCore
open RhoFloor.Push8CertK0HiA
open RhoFloor.Push8CertK0HiB
open RhoFloor.Push8CertK0HiC
open RhoFloor.Push8CertK1HiA
open RhoFloor.Push8CertK1HiB
open RhoFloor.Push8CertK1HiC
open RhoFloor.Push8CertK0LoA
open RhoFloor.Push8CertK0LoB
open RhoFloor.Push8CertK0LoC
open RhoFloor.Push8CertK1LoA
open RhoFloor.Push8CertK1LoB
open RhoFloor.Push8CertK1LoC
open RhoFloor.Push8CertPair3

private theorem k0hi_ordered_all (a b c d : ℕ) (sa sb qpair : Bool)
    (hab : a < b) (hb : b < 512) (hac : a < c) (hcd : c < d) (hd : d < 512)
    (hcb : c ≠ b) (hdb : d ≠ b) :
    ∃ v ∈ vsK0HiP8, v.testBit a = sa ∧ v.testBit b = sb ∧ v.testBit c = qpair ∧ v.testBit d = qpair := by
  have ha509 : a < 509 := by omega
  if h48 : a < 48 then
    exact cert_K0Hi_A_ordered a b c d sa sb qpair (Nat.zero_le _) h48 hab hb hac hcd hd hcb hdb
  else if h128 : a < 128 then
    exact cert_K0Hi_B_ordered a b c d sa sb qpair (by omega) h128 hab hb hac hcd hd hcb hdb
  else
    exact cert_K0Hi_C_ordered a b c d sa sb qpair (by omega) ha509 hab hb hac hcd hd hcb hdb

private theorem k1hi_ordered_all (a b c d : ℕ) (sa sb qpair : Bool)
    (hab : a < b) (hb : b < 512) (hac : a < c) (hcd : c < d) (hd : d < 512)
    (hcb : c ≠ b) (hdb : d ≠ b) :
    ∃ v ∈ vsK1HiP8, v.testBit a = sa ∧ v.testBit b = sb ∧ v.testBit c = qpair ∧ v.testBit d = qpair := by
  have ha509 : a < 509 := by omega
  if h48 : a < 48 then
    exact cert_K1Hi_A_ordered a b c d sa sb qpair (Nat.zero_le _) h48 hab hb hac hcd hd hcb hdb
  else if h128 : a < 128 then
    exact cert_K1Hi_B_ordered a b c d sa sb qpair (by omega) h128 hab hb hac hcd hd hcb hdb
  else
    exact cert_K1Hi_C_ordered a b c d sa sb qpair (by omega) ha509 hab hb hac hcd hd hcb hdb

private theorem k0lo_ordered_all (a b c d : ℕ) (sa sb qpair : Bool)
    (hab : a < b) (hb : b < 512) (hac : a < c) (hcd : c < d) (hd : d < 512)
    (hcb : c ≠ b) (hdb : d ≠ b) :
    ∃ v ∈ vsK0LoP8, v.testBit a = sa ∧ v.testBit b = sb ∧ v.testBit c = qpair ∧ v.testBit d = qpair := by
  have ha509 : a < 509 := by omega
  if h48 : a < 48 then
    exact cert_K0Lo_A_ordered a b c d sa sb qpair (Nat.zero_le _) h48 hab hb hac hcd hd hcb hdb
  else if h128 : a < 128 then
    exact cert_K0Lo_B_ordered a b c d sa sb qpair (by omega) h128 hab hb hac hcd hd hcb hdb
  else
    exact cert_K0Lo_C_ordered a b c d sa sb qpair (by omega) ha509 hab hb hac hcd hd hcb hdb

private theorem k1lo_ordered_all (a b c d : ℕ) (sa sb qpair : Bool)
    (hab : a < b) (hb : b < 512) (hac : a < c) (hcd : c < d) (hd : d < 512)
    (hcb : c ≠ b) (hdb : d ≠ b) :
    ∃ v ∈ vsK1LoP8, v.testBit a = sa ∧ v.testBit b = sb ∧ v.testBit c = qpair ∧ v.testBit d = qpair := by
  have ha509 : a < 509 := by omega
  if h48 : a < 48 then
    exact cert_K1Lo_A_ordered a b c d sa sb qpair (Nat.zero_le _) h48 hab hb hac hcd hd hcb hdb
  else if h128 : a < 128 then
    exact cert_K1Lo_B_ordered a b c d sa sb qpair (by omega) h128 hab hb hac hcd hd hcb hdb
  else
    exact cert_K1Lo_C_ordered a b c d sa sb qpair (by omega) ha509 hab hb hac hcd hd hcb hdb

/-- **5-Variable Full-32 Coverage (`secp256k1_exact_all32_output_quad_coord`):**
For EVERY output bit `j : Fin 256`, EVERY 4 distinct coordinate bits `a, b, c, d : Fin 512`,
and ALL 32 Boolean patterns `(sj, sa, sb, sc, sd)`, there exists a uniquely recovered scalar
`k ∈ [2^256 - n, n)` matching all 5 bits simultaneously! (23.18 trillion constraints.) -/
theorem secp256k1_exact_all32_output_quad_coord
    (j : Fin 256)
    (a b c d : Fin 512)
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d)
    (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d)
    (sj sa sb sc sd : Bool) :
    ∃ k : ℕ, 2 ^ 256 - Secp256k1.n ≤ k ∧ k < Secp256k1.n ∧
      k.testBit j.val = sj ∧
      encodeSecpPoint ((k : ZMod Secp256k1.n) • Secp256k1.gen) ⟨a.val + 1, by omega⟩ = sa ∧
      encodeSecpPoint ((k : ZMod Secp256k1.n) • Secp256k1.gen) ⟨b.val + 1, by omega⟩ = sb ∧
      encodeSecpPoint ((k : ZMod Secp256k1.n) • Secp256k1.gen) ⟨c.val + 1, by omega⟩ = sc ∧
      encodeSecpPoint ((k : ZMod Secp256k1.n) • Secp256k1.gen) ⟨d.val + 1, by omega⟩ = sd := by
  by_cases hj_lo : j.val < 128
  · cases sj
    · obtain ⟨v, hv, ha, hb, hc, hd⟩ :=
        all16_quad_of_ordered_p8 vsK0LoP8 k0lo_ordered_all a b c d hab hac had hbc hbd hcd sa sb sc sd
      obtain ⟨t, _, hlo, hhi, hbit, hpts⟩ := vsK0LoP8_mem_represents hv
      exact ⟨2 ^ 255 + t * 2 ^ 128, hlo, hhi, hbit j hj_lo,
        (hpts a).symm.trans ha, (hpts b).symm.trans hb, (hpts c).symm.trans hc, (hpts d).symm.trans hd⟩
    · obtain ⟨v, hv, ha, hb, hc, hd⟩ :=
        all16_quad_of_ordered_p8 vsK1LoP8 k1lo_ordered_all a b c d hab hac had hbc hbd hcd sa sb sc sd
      obtain ⟨t, _, hlo, hhi, hbit, hpts⟩ := vsK1LoP8_mem_represents hv
      exact ⟨2 ^ 255 - 1 - t * 2 ^ 128, hlo, hhi, hbit j hj_lo,
        (hpts a).symm.trans ha, (hpts b).symm.trans hb, (hpts c).symm.trans hc, (hpts d).symm.trans hd⟩
  · by_cases hj_255 : j.val = 255
    · cases sj
      · obtain ⟨v, hv, ha, hb, hc, hd⟩ :=
          all16_quad_of_ordered_p8 vsK1HiP8 k1hi_ordered_all a b c d hab hac had hbc hbd hcd sa sb sc sd
        obtain ⟨t, _, hlo, hhi, _, hbit255, hpts⟩ := vsK1HiP8_mem_represents hv
        exact ⟨2 ^ 255 - 1 - t, hlo, hhi, by rw [hj_255]; exact hbit255,
          (hpts a).symm.trans ha, (hpts b).symm.trans hb, (hpts c).symm.trans hc, (hpts d).symm.trans hd⟩
      · obtain ⟨v, hv, ha, hb, hc, hd⟩ :=
          all16_quad_of_ordered_p8 vsK0HiP8 k0hi_ordered_all a b c d hab hac had hbc hbd hcd sa sb sc sd
        obtain ⟨t, _, hlo, hhi, _, hbit255, hpts⟩ := vsK0HiP8_mem_represents hv
        exact ⟨2 ^ 255 + t, hlo, hhi, by rw [hj_255]; exact hbit255,
          (hpts a).symm.trans ha, (hpts b).symm.trans hb, (hpts c).symm.trans hc, (hpts d).symm.trans hd⟩
    · have hj_mid1 : 9 ≤ j.val := by omega
      have hj_mid2 : j.val ≤ 254 := by omega
      cases sj
      · obtain ⟨v, hv, ha, hb, hc, hd⟩ :=
          all16_quad_of_ordered_p8 vsK0HiP8 k0hi_ordered_all a b c d hab hac had hbc hbd hcd sa sb sc sd
        obtain ⟨t, _, hlo, hhi, hbit, _, hpts⟩ := vsK0HiP8_mem_represents hv
        exact ⟨2 ^ 255 + t, hlo, hhi, hbit j hj_mid1 hj_mid2,
          (hpts a).symm.trans ha, (hpts b).symm.trans hb, (hpts c).symm.trans hc, (hpts d).symm.trans hd⟩
      · obtain ⟨v, hv, ha, hb, hc, hd⟩ :=
          all16_quad_of_ordered_p8 vsK1HiP8 k1hi_ordered_all a b c d hab hac had hbc hbd hcd sa sb sc sd
        obtain ⟨t, _, hlo, hhi, hbit, _, hpts⟩ := vsK1HiP8_mem_represents hv
        exact ⟨2 ^ 255 - 1 - t, hlo, hhi, hbit j hj_mid1 hj_mid2,
          (hpts a).symm.trans ha, (hpts b).symm.trans hb, (hpts c).symm.trans hc, (hpts d).symm.trans hd⟩

/-- **XOR-Shifted 4-Variable Full-16 Coverage (`secp256k1_exact_xor_all16_output_coord_triple`):**
For EVERY output bit `j : Fin 256`, EVERY 4 distinct coordinate bits `a, b, c, d : Fin 512`,
and ALL 16 Boolean patterns `(t, sb, sc, sd)`, there exists a uniquely recovered scalar
`k ∈ [2^256 - n, n)` achieving `(k_j ⊕ x_a = t, x_b = sb, x_c = sc, x_d = sd)`!
(Immediate corollary of `secp256k1_exact_all32_output_quad_coord` with `sa = false`.) -/
theorem secp256k1_exact_xor_all16_output_coord_triple
    (j : Fin 256)
    (a b c d : Fin 512)
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d)
    (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d)
    (t sb sc sd : Bool) :
    ∃ k : ℕ, 2 ^ 256 - Secp256k1.n ≤ k ∧ k < Secp256k1.n ∧
      xor (k.testBit j.val)
          (encodeSecpPoint ((k : ZMod Secp256k1.n) • Secp256k1.gen) ⟨a.val + 1, by omega⟩) = t ∧
      encodeSecpPoint ((k : ZMod Secp256k1.n) • Secp256k1.gen) ⟨b.val + 1, by omega⟩ = sb ∧
      encodeSecpPoint ((k : ZMod Secp256k1.n) • Secp256k1.gen) ⟨c.val + 1, by omega⟩ = sc ∧
      encodeSecpPoint ((k : ZMod Secp256k1.n) • Secp256k1.gen) ⟨d.val + 1, by omega⟩ = sd := by
  obtain ⟨k, hlo, hhi, hk, ha, hb, hc, hd⟩ :=
    secp256k1_exact_all32_output_quad_coord j a b c d hab hac had hbc hbd hcd t false sb sc sd
  exact ⟨k, hlo, hhi, by rw [hk, ha]; cases t <;> rfl, hb, hc, hd⟩

/-- Re-export of `secp256k1_exact_all32_pair_output_triple_coord` (`23.18` trillion constraints). -/
theorem secp256k1_exact_all32_pair_output_triple_coord
    (j₁ j₂ : Fin 256) (hj : j₁ ≠ j₂)
    (a b c : Fin 512) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (b₁ b₂ sa sb sc : Bool) :
    ∃ k : ℕ, 2 ^ 256 - Secp256k1.n ≤ k ∧ k < Secp256k1.n ∧
      k.testBit j₁.val = b₁ ∧ k.testBit j₂.val = b₂ ∧
      encodeSecpPoint ((k : ZMod Secp256k1.n) • Secp256k1.gen) ⟨a.val + 1, by omega⟩ = sa ∧
      encodeSecpPoint ((k : ZMod Secp256k1.n) • Secp256k1.gen) ⟨b.val + 1, by omega⟩ = sb ∧
      encodeSecpPoint ((k : ZMod Secp256k1.n) • Secp256k1.gen) ⟨c.val + 1, by omega⟩ = sc :=
  Push8CertPair3.secp256k1_exact_all32_pair_output_triple_coord j₁ j₂ hj a b c hab hac hbc b₁ b₂ sa sb sc

/-- Re-export of the 800-point exact GF(2) dual basis (`dual800_exact_orthogonality_p8`). -/
theorem secp256k1_exact_dual800_orthogonality :
    ∃ (ks : Fin 800 → ℕ) (W : Fin 256 → Fin 800 → ZMod 2),
      (∀ t : Fin 800, 2 ^ 256 - Secp256k1.n ≤ ks t ∧ ks t < Secp256k1.n) ∧
      (∀ j : Fin 256, (∑ t : Fin 800, W j t) = 0) ∧
      (∀ j : Fin 256, ∀ a : Fin 512,
        (∑ t : Fin 800, W j t * (if encodeSecpPoint ((ks t : ZMod Secp256k1.n) • Secp256k1.gen) ⟨a.val + 1, by omega⟩ then (1 : ZMod 2) else 0)) = 0) ∧
      (∀ j j' : Fin 256,
        (∑ t : Fin 800, W j t * (if (ks t).testBit j'.val then (1 : ZMod 2) else 0)) =
          if j' = j then (1 : ZMod 2) else 0) :=
  Push8CertPair3.dual800_exact_orthogonality_p8

end RhoFloor.Push8Cert
