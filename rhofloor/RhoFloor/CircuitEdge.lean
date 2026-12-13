module

public import RhoFloor.CircuitDefs
public import Cslib.Computability.Circuit.Depth

/-!
# Outer Fence Edge 3: First Unconditional Non-Generic Boolean Circuit Bounds on `secp256k1`

Unlike `RhoFloor.GenericFloor` (which restricts adversaries to the Generic Group Model), every
theorem in this file applies to **arbitrary, unrestricted De Morgan fan-in-2 Boolean circuits**
`C : BoolCircuit 513 256` operating directly on the raw 513-bit representation of `secp256k1`
points:

1. `secp256k1_inputSupport_ge_255`: Every Boolean circuit solving `secp256k1` ECDLP with
   probability `≥ 1/2` MUST depend on at least `255` distinct input bits.
2. `secp256k1_x_only_ceiling`: Every Boolean circuit ignoring the `Y`-coordinate bits (`257..512`)
   can succeed on at most `(n + 1) / 2` scalars (reflecting the exact `{x, -x}` negation symmetry
   of `secp256k1`, and why Bitcoin compressed keys must retain the `Y` parity bit).
3. `secp256k1_exact_size_ge_256` & `secp256k1_exact_depth_ge_one`: Every exact Boolean circuit
   solving `secp256k1` ECDLP on all inputs MUST have at least `256` gates and depth `≥ 1`, proved
   by kernel-checking 18 concrete `secp256k1` scalar multiplications via `jacSMul`.

These establish the first unconditional non-generic foothold on the circuit-complexity side of
the map (all with **zero `sorry`s**).
-/

@[expose] public section

set_option maxRecDepth 32768
set_option exponentiation.threshold 600

namespace RhoFloor.CircuitEdge

open Cslib.Circuits
open RhoFloor.Secp256k1
open RhoFloor.CircuitDefs

/-! ## 1. Unconditional input-support lower bound for probability-`≥ 1/2` circuits -/

/-- Any Boolean circuit solving `secp256k1` ECDLP with probability `≥ 1/2` MUST read at least
`255` distinct input bits (`255 ≤ C.inputSupport.card`). -/
theorem secp256k1_inputSupport_ge_255 (C : BoolCircuit 513 256)
    (h : SolvesSecpWithProb C 1 2) :
    255 ≤ C.inputSupport.card := by
  -- Map each solved scalar `x ∈ secpSuccessSet C` to the restriction of `encodeSecpPoint (x • gen)`
  -- to `C.inputSupport`.
  let f : {x : ZMod n // x ∈ secpSuccessSet C} → (C.inputSupport → Bool) :=
    fun x i => encodeSecpPoint (x.1 • gen) i.1
  have hfinj : Function.Injective f := by
    intro x y hxy
    have hagree : ∀ i ∈ (C.inputSupport : Set (Fin 513)),
        encodeSecpPoint (x.1 • gen) i = encodeSecpPoint (y.1 • gen) i := by
      intro i hi
      exact congrFun hxy ⟨i, hi⟩
    have heval : evalBool C (encodeSecpPoint (x.1 • gen)) =
        evalBool C (encodeSecpPoint (y.1 • gen)) :=
      C.dependsOn_eval Boolean.interpretation hagree
    have hx : solvesSecpAt C x.1 := by
      have hmem := x.2
      unfold secpSuccessSet at hmem
      classical
      exact (Finset.mem_filter.mp hmem).2
    have hy : solvesSecpAt C y.1 := by
      have hmem := y.2
      unfold secpSuccessSet at hmem
      classical
      exact (Finset.mem_filter.mp hmem).2
    apply Subtype.ext
    rw [← hx, ← hy, heval]
  have hcard_le : secpSuccessCount C ≤ 2 ^ C.inputSupport.card := by
    have h1 := Fintype.card_le_of_injective f hfinj
    rw [Fintype.card_coe, Fintype.card_fun, Fintype.card_bool, Fintype.card_coe] at h1
    exact h1
  have hn_le : n ≤ 2 * 2 ^ C.inputSupport.card := by
    have hp : n ≤ 2 * secpSuccessCount C := by simpa [SolvesSecpWithProb] using h
    omega
  have hn_gt : 2 ^ 255 < n := by decide
  have hpow : 2 ^ 255 < 2 ^ (C.inputSupport.card + 1) := by
    rw [pow_succ']
    omega
  have hlt : 255 < C.inputSupport.card + 1 := (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp hpow
  omega

/-! ## 2. Negation symmetry: X-only circuits cannot beat `(n + 1) / (2n)` -/

/-- Negating a nonzero scalar `x` leaves bit `0` and all `256` `X`-coordinate bits of
`encodeSecpPoint (x • gen)` unchanged. -/
theorem encodeSecpPoint_neg_agree_le_256 (x : ZMod n) (i : Fin 513) (hi : i.val ≤ 256) :
    encodeSecpPoint ((-x) • gen) i = encodeSecpPoint (x • gen) i := by
  have hneg : ((-x) • gen).1 = -(x • gen).1 := by
    change ((-x) • gen).1 = (-(x • gen)).1
    rw [neg_smul]
  unfold encodeSecpPoint
  rw [hneg]
  cases hpt : (x • gen).1 with
  | zero =>
    rw [← WeierstrassCurve.Affine.Point.zero_def, neg_zero]
  | some ax ay hns =>
    simp only [encodeAffinePoint, WeierstrassCurve.Affine.Point.neg_some]
    by_cases h0 : i.val = 0
    · simp [h0]
    · simp [h0, hi]

/-- Any Boolean circuit that ignores all `Y`-coordinate bits (`257..512`) succeeds on at most
`(n + 1) / 2` scalars (exact bound `2 * secpSuccessCount C ≤ n + 1`). -/
theorem secp256k1_x_only_ceiling (C : BoolCircuit 513 256)
    (hXonly : ∀ i ∈ C.inputSupport, i.val ≤ 256) :
    2 * secpSuccessCount C ≤ n + 1 := by
  classical
  -- For any `x ≠ 0`, `x` and `-x` cannot BOTH be in `secpSuccessSet C`.
  have hnot_both : ∀ x : ZMod n, x ≠ 0 →
      ¬(x ∈ secpSuccessSet C ∧ -x ∈ secpSuccessSet C) := by
    rintro x hx0 ⟨hx, hnx⟩
    have hagree : ∀ i ∈ (C.inputSupport : Set (Fin 513)),
        encodeSecpPoint ((-x) • gen) i = encodeSecpPoint (x • gen) i :=
      fun i hi => encodeSecpPoint_neg_agree_le_256 x i (hXonly i hi)
    have heval : evalBool C (encodeSecpPoint ((-x) • gen)) =
        evalBool C (encodeSecpPoint (x • gen)) :=
      C.dependsOn_eval Boolean.interpretation hagree
    have h1 : solvesSecpAt C x := by
      unfold secpSuccessSet at hx; exact (Finset.mem_filter.mp hx).2
    have h2 : solvesSecpAt C (-x) := by
      unfold secpSuccessSet at hnx; exact (Finset.mem_filter.mp hnx).2
    have heq : -x = x := by
      unfold solvesSecpAt at h1 h2
      rw [← h2, heval, h1]
    have h2x : (2 : ZMod n) * x = 0 := by linear_combination -heq
    have h2ne : (2 : ZMod n) ≠ 0 := by
      intro h0
      have hdvd : n ∣ 2 := (ZMod.natCast_eq_zero_iff 2 n).mp h0
      have hle : n ≤ 2 := Nat.le_of_dvd (by decide) hdvd
      have hgt : 2 < n := by decide
      omega
    rcases mul_eq_zero.mp h2x with h20 | hx'
    · exact h2ne h20
    · exact hx0 hx'
  -- Partition: `S := secpSuccessSet C` and `S.erase 0` is disjoint from `(S.erase 0).image (-·)`.
  let S := secpSuccessSet C
  let S₀ := S.erase 0
  let Sneg := S₀.image (fun x : ZMod n => -x)
  have hdisj : Disjoint S₀ Sneg := by
    rw [Finset.disjoint_left]
    intro x hx hxn
    rcases Finset.mem_image.mp hxn with ⟨y, hy, hyx⟩
    have hx0 : x ≠ 0 := (Finset.mem_erase.mp hx).1
    have hxS : x ∈ S := (Finset.mem_erase.mp hx).2
    have hyS : y ∈ S := (Finset.mem_erase.mp hy).2
    have hy_eq : y = -x := by rw [← hyx, neg_neg]
    subst hy_eq
    exact hnot_both x hx0 ⟨hxS, hyS⟩
  have hcard_neg : Sneg.card = S₀.card :=
    Finset.card_image_of_injective S₀ neg_injective
  have hsub : S₀ ∪ Sneg ⊆ Finset.univ.erase (0 : ZMod n) := by
    intro x hx
    rw [Finset.mem_erase]
    refine ⟨?_, Finset.mem_univ x⟩
    rcases Finset.mem_union.mp hx with h1 | h2
    · exact (Finset.mem_erase.mp h1).1
    · rcases Finset.mem_image.mp h2 with ⟨y, hy, rfl⟩
      exact neg_ne_zero.mpr (Finset.mem_erase.mp hy).1
  have hcard_union : (S₀ ∪ Sneg).card ≤ n - 1 := by
    have hle := Finset.card_le_card hsub
    rw [Finset.card_erase_of_mem (Finset.mem_univ (0 : ZMod n)), Finset.card_univ, ZMod.card] at hle
    exact hle
  rw [Finset.card_union_of_disjoint hdisj, hcard_neg] at hcard_union
  have hS_le : S.card ≤ S₀.card + 1 := by
    change S.card ≤ (S.erase 0).card + 1
    by_cases h0 : (0 : ZMod n) ∈ S
    · have := Finset.card_erase_add_one h0
      omega
    · rw [Finset.erase_eq_of_notMem h0]; omega
  change 2 * S.card ≤ n + 1
  have hn1 : 1 ≤ n := n_prime.pos
  omega

/-! ## 3. Unconditional `C.size ≥ 256` & `C.depth ≥ 1` lower bound for exact `secp256k1` circuits -/

/-- Any natural `k` with `2^256 - n ≤ k < n` is recovered *bit-for-bit* by an exact circuit
(no wrap-around ambiguity `k + n < 2^256`). -/
private theorem evalBool_eq_encodeNat_of_exact {C : BoolCircuit 513 256}
    (hC : SolvesSecpExact C) {k : ℕ} (hlo : 2 ^ 256 - n ≤ k) (hhi : k < n) :
    evalBool C (encodeSecpPoint ((k : ZMod n) • gen)) = encodeNat 256 k := by
  have hsolve := hC (k : ZMod n)
  unfold solvesSecpAt at hsolve
  set out := evalBool C (encodeSecpPoint ((k : ZMod n) • gen))
  have hdec_lt : decodeNat out < 2 ^ 256 := by
    have hle : decodeNat out ≤ ∑ i : Fin 256, 2 ^ i.val := by
      unfold decodeNat
      refine Finset.sum_le_sum fun i _ => ?_
      split_ifs
      · exact le_refl _
      · exact Nat.zero_le _
    have hsum : ∑ i : Fin 256, 2 ^ i.val = 2 ^ 256 - 1 := by decide
    omega
  have hmod : decodeNat out % n = k := by
    have hval := congrArg ZMod.val hsolve
    rw [ZMod.val_natCast, ZMod.val_natCast_of_lt hhi] at hval
    exact hval
  have hdec_eq : decodeNat out = k := by
    have hdiv := Nat.div_add_mod (decodeNat out) n
    rw [hmod] at hdiv
    by_cases hq : decodeNat out / n = 0
    · rw [hq, mul_zero, zero_add] at hdiv; exact hdiv.symm
    · have hge1 : 1 ≤ decodeNat out / n := Nat.one_le_iff_ne_zero.mpr hq
      have hge_n : n ≤ n * (decodeNat out / n) := by
        simpa using Nat.mul_le_mul_left n hge1
      have hsum_ge : 2 ^ 256 ≤ n * (decodeNat out / n) + k := by omega
      omega
  have hk_lt : k < 2 ^ 256 := lt_trans hhi n_bit_bounds.2
  -- Two `Fin 256 → Bool` vectors with equal `decodeNat` are equal!
  have hdec_inj : ∀ a b : Fin 256 → Bool, decodeNat a = decodeNat b → a = b := by
    intro a b hab
    have hgen : ∀ (w : ℕ) (u v : Fin w → Bool), decodeNat u = decodeNat v → u = v := by
      intro w
      induction w with
      | zero => intro u v _; funext i; exact Fin.elim0 i
      | succ w ih =>
        intro u v huv
        unfold decodeNat at huv
        rw [Fin.sum_univ_succ, Fin.sum_univ_succ] at huv
        have hshift : ∀ f : Fin (w + 1) → Bool,
            (∑ i : Fin w, if f i.succ then 2 ^ i.succ.val else 0) =
              2 * decodeNat (fun i : Fin w => f i.succ) := by
          intro f
          unfold decodeNat
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ => ?_
          simp only [Fin.val_succ, pow_succ']
          split_ifs <;> ring
        rw [hshift u, hshift v] at huv
        simp only [Fin.val_zero, pow_zero] at huv
        have h0 : u 0 = v 0 := by
          cases hu : u 0 <;> cases hv : v 0 <;> simp [hu, hv] at huv ⊢ <;> omega
        have htail_eq : decodeNat (fun i : Fin w => u i.succ) =
            decodeNat (fun i : Fin w => v i.succ) := by
          rw [h0] at huv; omega
        have htail := ih (fun i => u i.succ) (fun i => v i.succ) htail_eq
        funext i
        cases i using Fin.cases with
        | zero => exact h0
        | succ j => exact congrFun htail j
    exact hgen 256 a b hab
  apply hdec_inj
  rw [hdec_eq, decodeNat_encodeNat 256 k hk_lt]

/-- All `256` output wires of any exact `secp256k1` circuit are pairwise distinct. -/
theorem exact_outputs_injective {C : BoolCircuit 513 256} (hC : SolvesSecpExact C) :
    Function.Injective C.outputs := by
  intro i j hij
  by_contra hne
  -- Choose `k ∈ [2^256 - n, n)` with `k.testBit i = true` and `k.testBit j = false`.
  let k : ℕ :=
    if i.val = 255 then 2 ^ 255
    else if i.val = 254 then 2 ^ 254
    else if j.val = 254 then
      if i.val = 253 then 2 ^ 253 else 2 ^ 253 + 2 ^ i.val
    else 2 ^ 254 + 2 ^ i.val
  have hlo : 2 ^ 256 - n ≤ k := by
    have hbase : 2 ^ 256 - n ≤ 2 ^ 253 := by decide
    have h253_le : 2 ^ 253 ≤ k := by
      dsimp only [k]
      split_ifs
      · decide
      · decide
      · exact le_refl _
      · exact Nat.le_add_right _ _
      · exact le_trans (by decide : 2 ^ 253 ≤ 2 ^ 254) (Nat.le_add_right _ _)
    exact le_trans hbase h253_le
  have hhi : k < n := by
    have h255_lt : 2 ^ 255 < n := by decide
    have hsum_lt : 2 ^ 254 + 2 ^ 253 < n := by decide
    dsimp only [k]
    split_ifs with hi255 hi254 hj254 hi253
    · exact h255_lt
    · exact lt_trans (by decide : 2 ^ 254 < 2 ^ 255) h255_lt
    · exact lt_trans (by decide : 2 ^ 253 < 2 ^ 255) h255_lt
    · have hi_le : i.val ≤ 252 := by have := i.isLt; omega
      have hpow : 2 ^ i.val ≤ 2 ^ 252 := Nat.pow_le_pow_right (by decide) hi_le
      have : 2 ^ 253 + 2 ^ 252 < n := by decide
      omega
    · have hi_le : i.val ≤ 253 := by have := i.isLt; omega
      have hpow : 2 ^ i.val ≤ 2 ^ 253 := Nat.pow_le_pow_right (by decide) hi_le
      omega
  have heq := evalBool_eq_encodeNat_of_exact hC hlo hhi
  have hout_eq : evalBool C (encodeSecpPoint ((k : ZMod n) • gen)) i =
      evalBool C (encodeSecpPoint ((k : ZMod n) • gen)) j := by
    simp only [evalBool, Circuit.eval, Function.comp_apply, hij]
  rw [heq] at hout_eq
  -- Show `encodeNat 256 k i = true` while `encodeNat 256 k j = false`.
  have htest_add : ∀ a b t : ℕ, b < a →
      (2 ^ a + 2 ^ b).testBit t = (decide (t = a) || decide (t = b)) := by
    intro a b t hba
    rw [Nat.testBit_eq_decide_div_mod_eq]
    by_cases hta : t = a
    · subst hta
      have hblt : 2 ^ b < 2 ^ t := Nat.pow_lt_pow_right (by decide) hba
      have hdiv : (2 ^ t + 2 ^ b) / 2 ^ t = 1 := by
        rw [add_comm, Nat.add_div_right _ (Nat.pow_pos (by decide)), Nat.div_eq_of_lt hblt]
      simp [hdiv]
    · by_cases htb : t = b
      · subst htb
        have hdvd : 2 * 2 ^ t ∣ 2 ^ a := by
          rw [← pow_succ']; exact Nat.pow_dvd_pow 2 (by omega)
        rcases hdvd with ⟨c, hc⟩
        have hdiv : (2 ^ a + 2 ^ t) / 2 ^ t = 2 * c + 1 := by
          have : 2 ^ a + 2 ^ t = 2 ^ t * (2 * c + 1) := by rw [hc]; ring
          rw [this, Nat.mul_div_right _ (Nat.pow_pos (by decide))]
        simp [hdiv, hta]
      · simp only [hta, htb, decide_false, Bool.or_self, decide_eq_false_iff_not]
        by_cases hlt : a < t
        · have hsum_lt : 2 ^ a + 2 ^ b < 2 ^ t := by
            have h1 : 2 ^ b < 2 ^ a := Nat.pow_lt_pow_right (by decide) hba
            have h2 : 2 * 2 ^ a ≤ 2 ^ t := by
              rw [← pow_succ']; exact Nat.pow_le_pow_right (by decide) (by omega)
            omega
          rw [Nat.div_eq_of_lt hsum_lt]; decide
        · by_cases hmid : b < t
          · have hgt : t < a := by omega
            have hdvd : 2 * 2 ^ t ∣ 2 ^ a := by
              rw [← pow_succ']; exact Nat.pow_dvd_pow 2 (by omega)
            rcases hdvd with ⟨c, hc⟩
            have hblt : 2 ^ b < 2 ^ t := Nat.pow_lt_pow_right (by decide) hmid
            have hdiv : (2 ^ a + 2 ^ b) / 2 ^ t = 2 * c := by
              rw [add_comm, hc, show 2 * 2 ^ t * c = 2 ^ t * (2 * c) by ring,
                Nat.add_mul_div_left _ _ (Nat.pow_pos (by decide)), Nat.div_eq_of_lt hblt, zero_add]
            rw [hdiv]; omega
          · have hltb : t < b := by omega
            have hdvd1 : 2 * 2 ^ t ∣ 2 ^ a := by
              rw [← pow_succ']; exact Nat.pow_dvd_pow 2 (by omega)
            have hdvd2 : 2 * 2 ^ t ∣ 2 ^ b := by
              rw [← pow_succ']; exact Nat.pow_dvd_pow 2 (by omega)
            rcases hdvd1 with ⟨c1, hc1⟩
            rcases hdvd2 with ⟨c2, hc2⟩
            have hdiv : (2 ^ a + 2 ^ b) / 2 ^ t = 2 * (c1 + c2) := by
              have : 2 ^ a + 2 ^ b = 2 ^ t * (2 * (c1 + c2)) := by rw [hc1, hc2]; ring
              rw [this, Nat.mul_div_right _ (Nat.pow_pos (by decide))]
            rw [hdiv]; omega
  have hti : k.testBit i.val = true := by
    dsimp only [k]
    split_ifs with hi255 hi254 hj254 hi253
    · rw [hi255, Nat.testBit_two_pow]; simp
    · rw [hi254, Nat.testBit_two_pow]; simp
    · rw [hi253, Nat.testBit_two_pow]; simp
    · have hlt : i.val < 253 := by have := i.isLt; omega
      rw [htest_add 253 i.val i.val hlt]; simp
    · have hlt : i.val < 254 := by have := i.isLt; omega
      rw [htest_add 254 i.val i.val hlt]; simp
  have htj : k.testBit j.val = false := by
    have hvne : i.val ≠ j.val := fun h => hne (Fin.ext h)
    dsimp only [k]
    split_ifs with hi255 hi254 hj254 hi253
    · rw [Nat.testBit_two_pow]; simp [show 255 ≠ j.val by omega]
    · rw [Nat.testBit_two_pow]; simp [show 254 ≠ j.val by omega]
    · rw [Nat.testBit_two_pow]; simp [show 253 ≠ j.val by omega]
    · have hlt : i.val < 253 := by have := i.isLt; omega
      rw [htest_add 253 i.val j.val hlt]
      simp [show j.val ≠ 253 by omega, hvne.symm]
    · have hlt : i.val < 254 := by have := i.isLt; omega
      rw [htest_add 254 i.val j.val hlt]
      simp [show j.val ≠ 254 by omega, hvne.symm]
  simp only [encodeNat, hti, htj] at hout_eq
  exact Bool.noConfusion hout_eq

/-- 18 verified `(x, ax, ay)` witness points on `secp256k1` (`2^256 - n ≤ x < n` and
`x • G = (ax, ay)`) whose bit patterns eliminate all `256 × 513` raw input-wire projections. -/
private def witnesses : List (ℕ × ℕ × ℕ) :=
  [ (0x5A5A5A5A3C3C3C3C69696969A5A5A5A5F0F0F0F0123456789ABCDEF013579BDF,
     0x15A118AB3BDB65601B40E415DAFBD036A9A3376B480B44D902CD83718152AAC3,
     0x94C8FAF783945CC28A9DCDDB4460371D0BB1D849F927696C882C24EE5D09C092),
    (0xB4B4B4B478787878D2D2D2D34B4B4B4BE1E1E1E02468ACF13579BDE026AF37BE,
     0xFF23C7986FC552EC7794FEE62876C34EE7A9F74453A4971FE1DE4FD29FD890CA,
     0xCC8FD28687626E5718CE2D07F18EEE14BE832A76136B822651820A59EA7DD128),
    (0x0F0F0F0EB4B4B4B53C3C3C3CF0F0F0F31823F5E98754632E10643E4369D0925C,
     0x8E900B9F34BDF8C2DBBE65ECB0B91E708515AEC1F97D9388267AA14A403A3BF6,
     0x833FC5983CC46513CC334EFDDEBF9CABD9AF8B64E7DA11EF943F51D539C89F01),
    (0x69696968F0F0F0F1A5A5A5A6969696990914E6D99988B9A6AB211D337D282E3B,
     0xCCD95FA0CFA5A441968BBD421AD4FCB20AECA26D59AC2ECF178311AEEC931CFF,
     0xCD9BB5EB6E1928CF8079CE33D9B3EBDA08FED656075229D6FF6686D82A37540A),
    (0xC3C3C3C32D2D2D2E0F0F0F103C3C3C3EFA05D7C9ABBD101F45DDFC23907FCA1A,
     0x0AD10ED55717EBC30163E0456CE83359B8F6BD718731830762D67C9CE4D60DED,
     0xBC4323EE31DF9365193679BFF2E281329ABF35978B1E1C1AB81005790AA22601),
    (0x1E1E1E1D6969696A78787879E1E1E1E63047EBD30EA8C65C20C87C86D3A124B8,
     0x16874C7728F06DFD96F77E972C0816A6DFD9A6C98A6E1A3A3E065C105E1BEB93,
     0xACE1499211AB3F58DA157CCADB03FF6580BEB7E615E99A1DCFDD5B9973CDD5F6),
    (0x78787877A5A5A5A6E1E1E1E38787878C2138DCC320DD1CD4BB855B76E6F8C097,
     0x000DD2F2B0CB415139BC562715CEF05E65380442A763D3CECA72012B83E7B6D6,
     0x708CD8198A560C7AAFC1827E2839CC9A041A90C259C4FF0C5771D9DC737C4433),
    (0xD2D2D2D1E1E1E1E34B4B4B4D2D2D2D321229CDB33311734D56423A66FA505C76,
     0x1BD07C1A1FB24B60FF1B5869B11AD146D04ED72EC5D8CAE2C4525421E99F31FE,
     0x919E78FB8621AA1B3FD46FFE8D9191ADC7317F2EAF59F5491B8FE94934B32434),
    (0x2D2D2D2C1E1E1E1FB4B4B4B6D2D2D2D9486BE1BC95FD298A312CBACA3D71B714,
     0x9C223765A90DD9568E76D3DAE6926EBDBEFC77C2A21BA14C7789D0C536DA4677,
     0x3330E7F2A27870243790EF5C0C5E0495DD3E908E0C887E7414704CC3CAB460EB),
    (0x878787865A5A5A5C1E1E1E207878787F395CD2ACA8318002CBE999BA50C952F3,
     0x0E04A6BF826CEE93015429CF7E5FD0084939FFF874622460C5E28F2EB311C4A3,
     0x197EA82E53E5EBDB268AF3445AAC85F14C6D019ED4D233995E341475D665B807),
    (0xE1E1E1E0969696988787878A1E1E1E252A4DC39CBA65D67B66A678AA6420EED2,
     0xBB6342F7AA683F6AEE2E79E099512CA7665384546076DFF26DB6520BDD066D56,
     0x66B4A4DFD0FF9EE62EF0CDE4E4D338223C3F9CE9EBA4BB8CEAA6CE8312FD582B),
    (0x3C3C3C3AD2D2D2D4F0F0F0F3C3C3C3CC608FD7A61D518CB84190F90DA7424970,
     0x17A378081539CF2D5FC7166FF1875FF504B5CB05B5B196E75820CAB787BFBE73,
     0x141FB6B620BD021DFE0C423B86829243250DD1ABB52616F3E9E311C046F99C9C),
    (0x969696950F0F0F115A5A5A5D696969725180C8962F85E330DC4DD7FDBA99E54F,
     0xC9929E25001F68936CB041836191E6B55B1B7EF07ED6741624A9D2EB73D21FC5,
     0xA458F7E5CF41B44A1A54AD911B5CD6CBEEC476FFBD7E382D2C5E187023605399),
    (0xF0F0F0EF4B4B4B4DC3C3C3C70F0F0F184271B98641BA39A9770AB6EDCDF1812E,
     0x8A1282F0047BA45A6A68897EF15F42E946D387BCC2A90862C6DA77DDDB789B64,
     0xC85F36899BA9959067BB6D00BE8CBC503E302A730B0BCDEEEE07F1992A7DE288),
    (0x4B4B4B498787878A2D2D2D30B4B4B4BF78B3CD8FA4A5EFE651F537511112DBCC,
     0xFA60E3E4124AC89BA9612C72B406C02A21B2D201CBF959CE787BC58F3E54775E,
     0x6718CE7C52D38B4142F652DFAA1D48A4702CEB23D590DD164679EE5D7B58AA74),
    (0xA5A5A5A3C3C3C3C69696969A5A5A5A6569A4BE7FB6DA465EECB21641246A77AB,
     0x8D5078DAC69EFF82D3E2DCA805DF27C42A4EAED9A19D8DF6A383361427727B63,
     0xD9B078B9C84379424252F5C02798FC3DAEEDF49136ABBEC40F45D34CC0008698),
    (0xE1E1E1DE9696969B8787878E1E1E1E31CA349625D42BD3172E430F4ECBACC11B,
     0x4518CE2262D3FE44897225469D61BED1603934A9D81894E1B087481B30991145,
     0x21001C3DCA1191B9DF70EEA18EBFCB2FD54A1333A4B01FDD03465789D01E12E4),
    (0xC3C3C3BF2D2D2D340F0F0F183C3C3C5839D37CDBDF490956D517296C5F976EAC,
     0x8D50CE8BA9B830BF2C2E858B553E409CB07CD2AAD368276B341E3352225ACCFF,
     0x38CD89CB5376AD500C7EC6037CF7F047EB1469BCB3D8EE847E39E9A987052C01) ]

/-- Check that a witness `(x, ax, ay)` satisfies `2^256 - n ≤ x < n`, `ax, ay < p`, and
`jacSMul 256 x (Gx, Gy, 1)` represents `(ax, ay)`. -/
private def checkWitness (w : ℕ × ℕ × ℕ) : Bool :=
  let (x, ax, ay) := w
  let J := jacSMul 256 x (Gx, Gy, 1)
  decide (2 ^ 256 - n ≤ x) && decide (x < n) &&
  decide (ax < p) && decide (ay < p) &&
  decide (J.2.2 % p ≠ 0) &&
  decide (J.1 % p = (ax * J.2.2 ^ 2) % p) &&
  decide (J.2.1 % p = (ay * J.2.2 ^ 3) % p)

private theorem witnesses_valid : witnesses.all checkWitness = true := by decide

/-- Bitmask of all `513` bits `1 | (ax <<< 1) | (ay <<< 257)`. -/
private def packPtBits (ax ay : ℕ) : ℕ :=
  1 + 2 * ax + 2 ^ 257 * ay

private def fullMask513 : ℕ := 2 ^ 513 - 1

/-- Bitmask of input bit positions `k < 513` whose value agrees with scalar bit `j` across all
witnesses in `ws`. -/
private def agreeMask (j : ℕ) (ws : List (ℕ × ℕ × ℕ)) : ℕ :=
  ws.foldl (fun acc (x, ax, ay) =>
    let P := packPtBits ax ay
    acc &&& (if x.testBit j then P else fullMask513 ^^^ P)) fullMask513

private theorem all_agreeMask_zero :
    (List.range 256).all (fun j => decide (agreeMask j witnesses = 0)) = true := by decide

private theorem testBit_packPtBits {ax ay : ℕ} (hax : ax < 2 ^ 256) (k : Fin 513) :
    (packPtBits ax ay).testBit k.val =
      (if k.val = 0 then true
       else if k.val ≤ 256 then ax.testBit (k.val - 1)
       else ay.testBit (k.val - 1 - 256)) := by
  unfold packPtBits
  by_cases h0 : k.val = 0
  · simp [h0, Nat.testBit_zero]
    omega
  · simp only [h0, ↓reduceIte]
    have hdiv1 : (1 + 2 * ax + 2 ^ 257 * ay) / 2 = ax + 2 ^ 256 * ay := by omega
    have htb1 : (1 + 2 * ax + 2 ^ 257 * ay).testBit k.val =
        (ax + 2 ^ 256 * ay).testBit (k.val - 1) := by
      have hk1 : k.val = (k.val - 1) + 1 := by omega
      conv_lhs => rw [hk1, Nat.testBit_succ, hdiv1]
    rw [htb1]
    by_cases hle : k.val ≤ 256
    · simp only [hle, ↓reduceIte]
      rw [Nat.testBit_eq_decide_div_mod_eq, Nat.testBit_eq_decide_div_mod_eq]
      have hsub : k.val - 1 < 256 := by omega
      have hdiv2 : 2 ^ (k.val - 1) ∣ 2 ^ 256 := Nat.pow_dvd_pow 2 (le_of_lt hsub)
      have hpow_gt : 2 * 2 ^ (k.val - 1) ∣ 2 ^ 256 := by
        rw [← pow_succ']
        exact Nat.pow_dvd_pow 2 (by omega)
      rcases hpow_gt with ⟨c, hc⟩
      have h1 : (ax + 2 ^ 256 * ay) / 2 ^ (k.val - 1) = ax / 2 ^ (k.val - 1) + 2 * (c * ay) := by
        have hrew : ax + 2 ^ 256 * ay = ax + 2 ^ (k.val - 1) * (2 * (c * ay)) := by
          rw [hc]; ring
        rw [hrew, Nat.add_mul_div_left _ _ (Nat.pow_pos (by decide : 0 < 2))]
      rw [h1]
      simp [Nat.add_mul_mod_self_left]
    · simp only [hle, ↓reduceIte]
      have hgt : 256 ≤ k.val - 1 := by omega
      have hsplit : k.val - 1 = 256 + (k.val - 1 - 256) := by omega
      rw [Nat.testBit_eq_decide_div_mod_eq, Nat.testBit_eq_decide_div_mod_eq]
      conv_lhs => rw [hsplit, pow_add, ← Nat.div_div_eq_div_mul]
      have hdiv256 : (ax + 2 ^ 256 * ay) / 2 ^ 256 = ay := by
        rw [Nat.add_mul_div_left _ _ (Nat.pow_pos (by decide : 0 < 2)), Nat.div_eq_of_lt hax, zero_add]
      rw [hdiv256]

private theorem testBit_fullMask513 (k : Fin 513) : fullMask513.testBit k.val = true := by
  unfold fullMask513
  rw [Nat.testBit_two_pow_sub_one]
  exact decide_eq_true k.isLt

private theorem agreeMask_foldl_true (j : ℕ) (k : Fin 513) (ws : List (ℕ × ℕ × ℕ)) (init : ℕ)
    (hinit : init.testBit k.val = true)
    (hall : ∀ w ∈ ws, w.1.testBit j = (packPtBits w.2.1 w.2.2).testBit k.val) :
    (ws.foldl (fun acc (x, ax, ay) =>
      let P := packPtBits ax ay
      acc &&& (if x.testBit j then P else fullMask513 ^^^ P)) init).testBit k.val = true := by
  induction ws generalizing init with
  | nil => exact hinit
  | cons hd tl ih =>
    rcases hd with ⟨x, ax, ay⟩
    simp only [List.foldl_cons]
    apply ih
    · have hhd := hall (x, ax, ay) (by simp)
      simp only [Nat.testBit_and, hinit, Bool.true_and]
      cases hx : x.testBit j
      · simp only [Bool.false_eq_true, ↓reduceIte]
        rw [Nat.testBit_xor, testBit_fullMask513, ← hhd, hx]; rfl
      · simp only [↓reduceIte]
        rw [← hhd, hx]
    · intro w hw
      exact hall w (by simp [hw])

private theorem witness_represents_point {x ax ay : ℕ} (h : checkWitness (x, ax, ay) = true) :
    2 ^ 256 - n ≤ x ∧ x < n ∧ ax < p ∧ ay < p ∧
    ∀ k : Fin 513, encodeSecpPoint ((x : ZMod n) • gen) k = (packPtBits ax ay).testBit k.val := by
  unfold checkWitness at h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  rcases h with ⟨⟨⟨⟨⟨⟨hlo, hhi⟩, haxp⟩, hayp⟩, hZne_m⟩, hX_m⟩, hY_m⟩
  refine ⟨hlo, hhi, haxp, hayp, fun k => ?_⟩
  have hrep := jacRep_smul_G 256 x (lt_trans hhi n_bit_bounds.2)
  set J := jacSMul 256 x (Gx, Gy, 1) with hJ_def
  have hZne : (J.2.2 : ZMod p) ≠ 0 := by
    intro h0
    exact hZne_m (Nat.mod_eq_zero_of_dvd ((ZMod.natCast_eq_zero_iff _ p).mp h0))
  rcases hrep with ⟨hZ0, _⟩ | ⟨px, py, hns, _, hpt, hX, hY⟩
  · exact absurd hZ0 hZne
  · have hXc : (J.1 : ZMod p) = (ax : ZMod p) * (J.2.2 : ZMod p) ^ 2 := by
      have h1 : (J.1 : ZMod p) = ((ax * J.2.2 ^ 2 : ℕ) : ZMod p) := by
        rw [← ZMod.natCast_mod J.1 p, ← ZMod.natCast_mod (ax * J.2.2 ^ 2) p, hX_m]
      simpa only [Nat.cast_mul, Nat.cast_pow] using h1
    have hYc : (J.2.1 : ZMod p) = (ay : ZMod p) * (J.2.2 : ZMod p) ^ 3 := by
      have h1 : (J.2.1 : ZMod p) = ((ay * J.2.2 ^ 3 : ℕ) : ZMod p) := by
        rw [← ZMod.natCast_mod J.2.1 p, ← ZMod.natCast_mod (ay * J.2.2 ^ 3) p, hY_m]
      simpa only [Nat.cast_mul, Nat.cast_pow] using h1
    have hpx : px = (ax : ZMod p) :=
      mul_right_cancel₀ (pow_ne_zero 2 hZne) (hX.symm.trans hXc)
    have hpy : py = (ay : ZMod p) :=
      mul_right_cancel₀ (pow_ne_zero 3 hZne) (hY.symm.trans hYc)
    have hpt_sub : ((x : ZMod n) • gen).1 = .some px py hns := by
      rw [zmod_smul_gen_val, ZMod.val_natCast_of_lt hhi, hpt]
    have hpx_val : px.val = ax := by rw [hpx, ZMod.val_natCast_of_lt haxp]
    have hpy_val : py.val = ay := by rw [hpy, ZMod.val_natCast_of_lt hayp]
    rw [testBit_packPtBits (lt_trans haxp p_bit_bounds.2) k]
    unfold encodeSecpPoint encodeAffinePoint
    rw [hpt_sub]
    dsimp only
    rw [hpx_val, hpy_val]

/-- No output wire of an exact `secp256k1` circuit can be a raw input wire `.input k`. -/
theorem exact_output_ne_input {C : BoolCircuit 513 256} (hC : SolvesSecpExact C)
    (j : Fin 256) (k : Fin 513) :
    C.outputs j ≠ Wire.input k := by
  intro hwire
  have hall : ∀ w ∈ witnesses, w.1.testBit j.val = (packPtBits w.2.1 w.2.2).testBit k.val := by
    intro w hw
    rcases w with ⟨x, ax, ay⟩
    have hchk : checkWitness (x, ax, ay) = true := List.all_eq_true.mp witnesses_valid _ hw
    obtain ⟨hlo, hhi, _, _, hbits⟩ := witness_represents_point hchk
    have heval := evalBool_eq_encodeNat_of_exact hC hlo hhi
    have hj := congrFun heval j
    simp only [evalBool, Circuit.eval, Function.comp_apply, hwire, Program.trace, Wire.elim_input,
      encodeNat] at hj
    rw [hbits k] at hj
    exact hj.symm
  have hmask_tb : (agreeMask j.val witnesses).testBit k.val = true :=
    agreeMask_foldl_true j.val k witnesses fullMask513 (testBit_fullMask513 k) hall
  have hmask_zero : agreeMask j.val witnesses = 0 := by
    have hmem : j.val ∈ List.range 256 := List.mem_range.mpr j.isLt
    have hdec := List.all_eq_true.mp all_agreeMask_zero j.val hmem
    exact of_decide_eq_true hdec
  rw [hmask_zero, Nat.zero_testBit] at hmask_tb
  exact Bool.noConfusion hmask_tb

/-- **Unconditional non-generic gate-count lower bound for exact `secp256k1` circuits:**
Every De Morgan fan-in-2 Boolean circuit solving `secp256k1` ECDLP on all inputs MUST have at
least `256` gates (`256 ≤ C.size`). -/
theorem secp256k1_exact_size_ge_256 (C : BoolCircuit 513 256) (hC : SolvesSecpExact C) :
    256 ≤ C.size := by
  -- Every output wire is a gate wire (never a raw input wire), and all 256 are distinct.
  have hgate : ∀ j : Fin 256, ∃ g : Fin C.size, C.outputs j = Wire.gate g := by
    intro j
    cases hw : C.outputs j with
    | input k => exact absurd hw (exact_output_ne_input hC j k)
    | gate g => exact ⟨g, rfl⟩
  choose g hg using hgate
  have hginj : Function.Injective g := by
    intro i j hij
    apply exact_outputs_injective hC
    rw [hg i, hg j, hij]
  have hle := Fintype.card_le_of_injective g hginj
  simpa using hle

private theorem program_depths_pos {σ : Signature} {n g : ℕ} (P : Program σ n g) (i : Fin g) :
    0 < P.depths i := by
  induction P with
  | empty => exact Fin.elim0 i
  | gate P line ih =>
    cases i using Fin.lastCases with
    | last =>
      rw [Program.depths_gate_last]
      exact Line.depth_pos line P.wireDepths
    | cast j =>
      rw [Program.depths_gate_castSucc]
      exact ih j

/-- Corollary: every exact `secp256k1` Boolean circuit has depth at least `1`. -/
theorem secp256k1_exact_depth_ge_one (C : BoolCircuit 513 256) (hC : SolvesSecpExact C) :
    1 ≤ C.depth := by
  cases hw : C.outputs ⟨0, by decide⟩ with
  | input k => exact absurd hw (exact_output_ne_input hC ⟨0, by decide⟩ k)
  | gate g =>
    have hgt : 0 < C.outputDepths ⟨0, by decide⟩ := by
      simp only [Circuit.outputDepths, Function.comp_apply, hw, Program.wireDepths_gateWire]
      exact program_depths_pos C.program g
    have hle : C.outputDepths ⟨0, by decide⟩ ≤ C.depth :=
      Circuit.outputDepths_le_depth C ⟨0, by decide⟩
    omega

end RhoFloor.CircuitEdge
