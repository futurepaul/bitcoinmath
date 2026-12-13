module

public import RhoFloor.CircuitEdge

/-!
# Outer Fence Edge 4: Second-Generation Unconditional Non-Generic Circuit Floor (`≥ 384` Gates, Depth `≥ 2`)

Pushes the unconditional lower bound for **arbitrary, unrestricted De Morgan fan-in-2 Boolean
circuits** `C : BoolCircuit 513 256` solving Bitcoin's `secp256k1` ECDLP exactly (`SolvesSecpExact C`)
strictly beyond the `256`-gate / depth-`1` barrier of `RhoFloor.CircuitEdge`:

1. `secp256k1_exact_inputSupport_ge_256`: Every exact `secp256k1` circuit must depend on at least
   `256` distinct input bits (`256 ≤ C.inputSupport.card`), hence at least `255` X/Y coordinate bits.
2. `exact_output_gate_no_coord_input`: By kernel-verifying 29 concrete `secp256k1` witness points
   whose scalar/point bit patterns hit all four truth-table combinations `(T,T), (T,F), (F,T), (F,F)`
   for every `(output bit j, coordinate bit a) ∈ Fin 256 × {1..512}`, NO output gate of `C` can
   directly read ANY X- or Y-coordinate input wire (`1 ≤ a.val`).
3. `secp256k1_exact_size_ge_384`: Since all `≥ 255` coordinate input bits in `C.inputSupport` must
   enter through non-output internal gates (each of fan-in `≤ 2`), there are at least `128` internal
   gates disjoint from the `256` distinct output gates, yielding **`384 ≤ C.size`**.
4. `secp256k1_exact_every_output_depth_ge_two` & `secp256k1_exact_depth_ge_two`: Every output gate
   must read at least one earlier gate wire (it cannot be constant or read only the infinity flag
   bit `0`), forcing depth `≥ 2` on every single output wire and hence **`2 ≤ C.depth`**.
-/

@[expose] public section

set_option maxRecDepth 32768
set_option exponentiation.threshold 600

namespace RhoFloor.CircuitFloor2

open Cslib.Circuits
open RhoFloor.Secp256k1
open RhoFloor.CircuitDefs
open RhoFloor.CircuitEdge

/-! ## 1. Unconditional `256`-bit input-support lower bound for exact `secp256k1` circuits -/

/-- Any exact Boolean circuit solving `secp256k1` ECDLP on all `n` scalars MUST read at least
`256` distinct input bits (`256 ≤ C.inputSupport.card`). -/
theorem secp256k1_exact_inputSupport_ge_256 (C : BoolCircuit 513 256)
    (hC : SolvesSecpExact C) :
    256 ≤ C.inputSupport.card := by
  let f : ZMod n → (C.inputSupport → Bool) :=
    fun x i => encodeSecpPoint (x • gen) i.1
  have hfinj : Function.Injective f := by
    intro x y hxy
    have hagree : ∀ i ∈ (C.inputSupport : Set (Fin 513)),
        encodeSecpPoint (x • gen) i = encodeSecpPoint (y • gen) i :=
      fun i hi => congrFun hxy ⟨i, hi⟩
    have heval : evalBool C (encodeSecpPoint (x • gen)) =
        evalBool C (encodeSecpPoint (y • gen)) :=
      C.dependsOn_eval Boolean.interpretation hagree
    have hx := hC x
    have hy := hC y
    unfold solvesSecpAt at hx hy
    rw [← hx, ← hy, heval]
  have hcard_le : n ≤ 2 ^ C.inputSupport.card := by
    have h1 := Fintype.card_le_of_injective f hfinj
    rw [ZMod.card, Fintype.card_fun, Fintype.card_bool, Fintype.card_coe] at h1
    exact h1
  have hn_gt : 2 ^ 255 < n := by decide
  have hpow : 2 ^ 255 < 2 ^ C.inputSupport.card := lt_of_lt_of_le hn_gt hcard_le
  have hlt : 255 < C.inputSupport.card := (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp hpow
  omega

/-! ## 2. Exact bit-for-bit recovery and 29 kernel-verified 4-pattern `secp256k1` witnesses -/

/-- Any natural `k` with `2^256 - n ≤ k < n` is recovered bit-for-bit by an exact circuit. -/
theorem evalBool_eq_encodeNat_of_exact {C : BoolCircuit 513 256}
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

/-- 29 verified `(x, ax, ay)` witness points on `secp256k1` (`2^256 - n ≤ x < n` and
`x • G = (ax, ay)`) whose scalar and coordinate bits realize all four truth-table combinations
`(T,T), (T,F), (F,T), (F,F)` for every output bit `j ∈ 0..255` and coordinate bit `a ∈ 1..512`. -/
private def witnesses2 : List (ℕ × ℕ × ℕ) :=
  [ (0x3E82679A623DC9CA997F929AF7C5D382D763F978F86923DFC58BEDCBBEF377C5,
     0x025D770000B805A46E578DAD08FEA98E73E92DBDE0F60A5F2630CDA8B77E2534,
     0x4C9E1A34E0D3B109C2B289CB176CACB84486D1608242EDA9A817CA7010E55327),
    (0xBEBCA4C7D51A971F6413EC20CE27E0146C9BDEA768A4B454E9563ABC14DC8F32,
     0x001A79A87565CCA306816BA887B23297862D180A17B8B344E38343647F9360AA,
     0x7E2F92FBBEC047F79DCF40BD93A7BD1C81479C16FB7482CA3508DB59FF4CF5D8),
    (0xDEAF1838FC9AF0C571E26C4B60BB2F792BEB61FF875B44CF325B045302B451CD,
     0x89A21D64A751D6A495836C5BF5EC48680D3CA4E673BAF919EDEE490859585934,
     0xB4885684EA03CF615207E23B52181ADD7AFDDAD1577CAC34DFB62377B880CA7C),
    (0xA9D25BB2C90C4A129C9E97D9F76ADB65485C0469A74A9BFF109C6F276E0CB7CC,
     0xFF71EF3BA00E7A41484DDFCBBB198CD3E9184A69FB8544A095D63EC6243D907A,
     0x1D8E36FACA0901719DCCA0E6A62ED72633B221C2483CE7C1154F618F841D9640),
    (0x414B9B0CBB9777EC47270C39A6CEE68FF7EAAE5C0393BC20DE659C31FDB519F5,
     0xE8A1DEF98282DAFED0648DFBDF937B20C7C1AB9790072C3097C059B10C2AF2A7,
     0xA129CAE3D9C70EF9E840C97621001A49F4CA032EE37E29690DB96E3A83353C1E),
    (0x01E0FB2D8E6BA4EEF1ED7B67486FC8EF1D17132BBA4D46311136F884454AEE77,
     0x92177DB8255F3548C597BAE8ADBCE88BFD1F962DEDD04686499D27F5D0F5D2BD,
     0x4E31A347B555BAF87244928B07374CAA8AEC4EBC6E823E1B70ED70101D228735),
    (0xCAE25874E0D58918E3E1325D7411149D169267F1194214AFAF69D12DF1EBB866,
     0x021006739A4CB9059E5AE37A8206D6BB433853D0BF0CFAF0204DC02C1DCAE458,
     0xFF6EFBD482EE3F0C5B9A25541ED26621FFD32EC91B7EC7C8E0F29EC81C6BAD04),
    (0xCB72A4456762607AA25A4FF62E09CA537A5B4A6CDCAB1EF25132E7C3D84E493A,
     0x9B9EA61E161B9E98B2B83505C747693DD3FC1395756F77D29A9768B778D4927B,
     0x885CF8014C7CB09DDFC98B32E10155BE5FBFFA81E9A371E5EAD7674F28653C82),
    (0x606F15923B9E7737145211D622EDF82E1B36F84980DCFB44066B7BBC110BFAD7,
     0xCE8F21B2CC099EB0BD815F48E42CA06556C23E6072F6CB636B57B2E341214DD4,
     0x92F0EE4C5CFACEEB29F3F7F0B5B093E4FB3DFCD710CEC61AD9C91AFE3C920653),
    (0x261F49FA43F69374C93556AB0898BEF828036569C089C3CA3D8F73EEC9CC93A0,
     0x7F42049EB0846859A92EC2107DF83BD92CE45FEAA7FA1348163C44207E279E3F,
     0x02B3067E91DDC514D8577D10985FC6EC7C1A322FF035D1C54E83157DC3557F2B),
    (0x9109609F2D4DF7D53DE62AB0E7EA84CCF7281D01ECCE5F975F401DF0A2126652,
     0x52F686185ED81A1142790DC118881FCFA7811F078AD0DC78E2E6D254B6C59D02,
     0x6F55477D4D9BEC449F232838255A7D7216A8F8EFA68A582D4630738A1BCEFB2F),
    (0x585E612216B5224AAE0C63D78CC7D65FCDBC29D7A8136A739F6C0C144AB0549C,
     0x671D4AB175356F88326A7F99FE83D71116E1ECB7294217BA612A68C300397193,
     0x92AB3505BDD8413EC83B723CCDC3F734983E5C7A1E25BD1652A4EF4073A00438),
    (0xEE78C6F4E5AEF62415B1F86C701C9B25F6F484992E9063986A7DEC41EFD6EF90,
     0x01532A0F2B102F663834F024C0E5BCE1EA02FEE1AFEE198F6339B241A57405A3,
     0xACDE896C6F5DCB70AA6860175E5C0A09875A754432F2126CDFABB813E0DB0ED8),
    (0xA18C05CD81A3D4918FABAB0F8B18550F365A428F4760B563F60DEA106BA9BDE6,
     0x95E6B05961F754A9808AD01D318FE3D701196CBA0650209D104B1E8C29E317A2,
     0xD996F35D9F3E4877F2F5D77722B1A407F1BC3CA6E2C3E976E93EA8ADCE8DC59B),
    (0xAED9BE298428695143DE9787809852E5683585E37563C4308EFC11D0832A4E89,
     0xAA2F304BAAE8F791AFD467EE21391B099BC294D384BDE768F3AECA3FBB75E789,
     0x5DBDB0C206D80518D1D4A20E6B4040DFA3DD7190A34C7D7C2884D28C44AC6385),
    (0xF928F49A5B5317E9FA3E876F0951230872F84EDC317DCF67AC2A4B4F303BC4AC,
     0x03B5DEAF3119BA49969E3A491457C5BA3CCA48D59727FE5135E14C5608149ED2,
     0x000045F9A7257CB7365013E4A67C5FDF0F71AC4A96D3AEC1A7212257A7E65B9C),
    (0x629DB7B5D51CAFAD300DE4CD506653E4A9CB8B6C77AF9EA72981C0A0C8B53851,
     0x9D88E911CEE89EAAE1332051A618E3B438DDA8096E8EE7176A16A28C9830DA1A,
     0x7D756F78EBECC796E55126DF99A240FFAD90AE90F334F26184A1DFC304796888),
    (0x74209E48F7CF969CCF869933B7C76C8AEBCCFA1EC25CE0A0157597562A1AF595,
     0xF8DEC2670787442365601B92BE8824314A7E650229FF0C06233A1D0CA056F566,
     0xC65EFDCBC26EBD2CB3B31F8DC189EF5F57CC011E1845988CB4C3A15689915CAE),
    (0x47C7BC864C8D9CB8EA454F69158C2322E8D8BC75261FF10AC3EA8516A3F6DD9D,
     0xDFC16F6ABEA44707FAF64D9E8933339E9C2B1046CA23B795DDF6D1A6F4B580E4,
     0x60BD8CBEC5C3708B090DE975BE94032AB965712927C9875CE72C63E2B7A3825C),
    (0x5C23EC737C22EAE06C1B7606B1ED6614D24AC890EE9D08585756E06CF673BD16,
     0x542BDBE329CCF4B5E35FC0FF304CB5F23682387FA27246CAE92711C28E9BEB7D,
     0x4D084C75A989C3D82CDEDCF7B9E68E70E0E1DF36F1921FB90E7A34999D0A806E),
    (0xD27C0A4AEE3A1237571F91AE70F1C82DBC4EBBDF35C64E62F9BB724D950C1BE2,
     0x34566150CD636B1C075220CE9ACAA95A4CE27DFEDC14FD0DD2E9079DAA4CD3BA,
     0xBA906A9E50015836621E3DD69ADDC6F508CBD3FFA4E57D5ED3C78619CCD16FC2),
    (0x2738BF9C89DDCC1944690599284EB059D83AE97478D4792F0B887C64ED3E2652,
     0xCEFAF9E7EFD5F37F03CFD226231030961087A3C7F5CFE51454768FCDB3AD4353,
     0xC90FD1CD94FF396856EFDC9AEAB8FFF4D5CF2A11F5B5CA723DD50FB6DB1E4DC0),
    (0x4D5462BBBC252BB8974B2BD57702C2B11AE7E0C734225708EE5C0832D0885373,
     0x643E8A69402E851E903E76C0EFCE92F75627BC5AE74170E1548327855BC8A65B,
     0x220F99277E709D10BA4BA3D7DA4D90687E5780C02E419EE4A5C6F571626220DF),
    (0xF925A7B8ED20AE97E04664E52EEDF62DCD072CBEC0D7D0F5FBD0E32E676E13DB,
     0x8925B58F88452B06C0156B2210CB1981216DC3F7D569F3C8418EFDA2EBBE4B3E,
     0xAAB365AB6B0408D6456287C161BF012A2C16FBA08EB64502F6C2913103C1E3FA),
    (0xF5AC42C3FF7CEF88839F22EB073F31EE46CA30D832C518DB77EA4F468531E9CF,
     0x77A9097FAB662DB50CB2312F56FFCB07B3AF2E0CF9AE020B9CC80C329588DEE8,
     0xD72951772A44EEC1C54A7B2DC53277535B4B8F6DDB50A605EC586867CB2081E9),
    (0x8BD07CDB8ECEC850B7183B559C56E17E3340F723DFFB560E7595A1A667C7FCA4,
     0x204CD74EB75CB48CD91B0989845457B7C0DFEDABA9E445FFFCAA23E020CDC5DE,
     0x5865706C2B150E65B71AB3EF462A9BD202AD5E516C8C3B6B2935FCDEA03271EB),
    (0xB260A75657693DA25E64D62AF0D5BA0EDA1BA5877E204626DDC8818CDFA06C86,
     0x681EA082BE07550EB561F8C3C24848AFAB13BEE0D64FF8D93687D619C6BD84FB,
     0x65DFF7E828E14070CDBC1BA5F563E06328322E1DC5EB067E2621E13D3E2FEEBC),
    (0xBA59FDF126FDC880FF53529D87B5405D6A1F745A74E9AAEB6B8FE5F2B77A6C3A,
     0xC3E4EFE38E9221279C88BA5FCDA6F6BAC0F374FF840CD43BECA435DBE194E264,
     0x50C0BA6E53FC09BBCDA198A4ED85D33233125F691547DE3D28943C25802A2D79),
    (0xFB07EFD100C3446EB16F3386CFF17B9F13C1A34653C6CFC314D33E607A6468FB,
     0xE203322233EB79957EE55E0C05CFA76D231C7A09661E5B4FF5043E4C432BF23C,
     0x2A034763D8E3C569082DABE57DC49B3CD1A321481407FF0F809BC14F7970C049) ]

private def checkWitness (w : ℕ × ℕ × ℕ) : Bool :=
  let (x, ax, ay) := w
  let J := jacSMul 256 x (Gx, Gy, 1)
  decide (2 ^ 256 - n ≤ x) && decide (x < n) &&
  decide (ax < p) && decide (ay < p) &&
  decide (J.2.2 % p ≠ 0) &&
  decide (J.1 % p = (ax * J.2.2 ^ 2) % p) &&
  decide (J.2.1 % p = (ay * J.2.2 ^ 3) % p)

private theorem witnesses2_valid : witnesses2.all checkWitness = true := by decide

private def packPtBits (ax ay : ℕ) : ℕ :=
  1 + 2 * ax + 2 ^ 257 * ay

private def fullMask513 : ℕ := 2 ^ 513 - 1

private def coordMask : ℕ := 2 ^ 513 - 2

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
      have hsplit : k.val - 1 = 256 + (k.val - 1 - 256) := by omega
      rw [Nat.testBit_eq_decide_div_mod_eq, Nat.testBit_eq_decide_div_mod_eq]
      conv_lhs => rw [hsplit, pow_add, ← Nat.div_div_eq_div_mul]
      have hdiv256 : (ax + 2 ^ 256 * ay) / 2 ^ 256 = ay := by
        rw [Nat.add_mul_div_left _ _ (Nat.pow_pos (by decide : 0 < 2)), Nat.div_eq_of_lt hax, zero_add]
      rw [hdiv256]

private theorem testBit_packPtBits_zero (ax ay : ℕ) :
    (packPtBits ax ay).testBit 0 = true := by
  unfold packPtBits
  simp [Nat.testBit_zero]
  omega

private theorem testBit_fullMask513 (k : Fin 513) : fullMask513.testBit k.val = true := by
  unfold fullMask513
  rw [Nat.testBit_two_pow_sub_one]
  exact decide_eq_true k.isLt

private theorem testBit_coordMask (a : Fin 513) (ha : 1 ≤ a.val) :
    coordMask.testBit a.val = true := by
  have hcoord : coordMask = 2 * (2 ^ 512 - 1) := by decide
  have ha1 : a.val = (a.val - 1) + 1 := by omega
  rw [hcoord, ha1, Nat.testBit_succ]
  have hdiv : 2 * (2 ^ 512 - 1) / 2 = 2 ^ 512 - 1 := by decide
  rw [hdiv, Nat.testBit_two_pow_sub_one]
  exact decide_eq_true (by have := a.isLt; omega)

/-- Bitmask of input bit positions `a < 513` where some witness in `ws` satisfies
`x.testBit j = outBit` and `(packPtBits ax ay).testBit a = inBit`. -/
private def seenMask (outBit inBit : Bool) (j : ℕ) (ws : List (ℕ × ℕ × ℕ)) : ℕ :=
  ws.foldl (fun acc (x, ax, ay) =>
    if x.testBit j = outBit then
      let P := packPtBits ax ay
      acc ||| (if inBit then P else fullMask513 ^^^ P)
    else acc) 0

private def checkAllFour (j : ℕ) : Bool :=
  decide (seenMask true true j witnesses2 &&& coordMask = coordMask) &&
  decide (seenMask true false j witnesses2 &&& coordMask = coordMask) &&
  decide (seenMask false true j witnesses2 &&& coordMask = coordMask) &&
  decide (seenMask false false j witnesses2 &&& coordMask = coordMask)

private theorem all_four_patterns_seen :
    (List.range 256).all checkAllFour = true := by decide

private theorem seenMask_foldl_false (outBit inBit : Bool) (j : ℕ) (a : Fin 513)
    (ws : List (ℕ × ℕ × ℕ)) (init : ℕ)
    (hinit : init.testBit a.val = false)
    (hno : ∀ w ∈ ws, ¬(w.1.testBit j = outBit ∧ (packPtBits w.2.1 w.2.2).testBit a.val = inBit)) :
    (ws.foldl (fun acc (x, ax, ay) =>
      if x.testBit j = outBit then
        let P := packPtBits ax ay
        acc ||| (if inBit then P else fullMask513 ^^^ P)
      else acc) init).testBit a.val = false := by
  induction ws generalizing init with
  | nil => exact hinit
  | cons hd tl ih =>
    rcases hd with ⟨x, ax, ay⟩
    simp only [List.foldl_cons]
    apply ih
    · by_cases hxeq : x.testBit j = outBit
      · simp only [hxeq, ↓reduceIte, Nat.testBit_or, hinit, Bool.false_or]
        have hne : (packPtBits ax ay).testBit a.val ≠ inBit := fun hin =>
          hno (x, ax, ay) (by simp) ⟨hxeq, hin⟩
        cases inBit
        · simp only [Bool.false_eq_true, ↓reduceIte, Nat.testBit_xor, testBit_fullMask513]
          cases hP : (packPtBits ax ay).testBit a.val
          · exact absurd hP hne
          · rfl
        · simp only [↓reduceIte]
          cases hP : (packPtBits ax ay).testBit a.val
          · rfl
          · exact absurd hP hne
      · simp only [hxeq, ↓reduceIte]
        exact hinit
    · intro w hw
      exact hno w (by simp [hw])

private theorem exists_witness_pattern (j : Fin 256) (a : Fin 513) (ha : 1 ≤ a.val)
    (outBit inBit : Bool) :
    ∃ w ∈ witnesses2,
      w.1.testBit j.val = outBit ∧
      (packPtBits w.2.1 w.2.2).testBit a.val = inBit := by
  by_contra hnone
  have hno : ∀ w ∈ witnesses2,
      ¬(w.1.testBit j.val = outBit ∧ (packPtBits w.2.1 w.2.2).testBit a.val = inBit) := by
    intro w hw hpair
    exact hnone ⟨w, hw, hpair⟩
  have hfalse : (seenMask outBit inBit j.val witnesses2).testBit a.val = false :=
    seenMask_foldl_false outBit inBit j.val a witnesses2 0 (Nat.zero_testBit a.val) hno
  have hmem : j.val ∈ List.range 256 := List.mem_range.mpr j.isLt
  have hchk := List.all_eq_true.mp all_four_patterns_seen j.val hmem
  unfold checkAllFour at hchk
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hchk
  have hmask : seenMask outBit inBit j.val witnesses2 &&& coordMask = coordMask := by
    cases outBit <;> cases inBit
    · exact hchk.2
    · exact hchk.1.2
    · exact hchk.1.1.2
    · exact hchk.1.1.1
  have htb := congrArg (fun m => m.testBit a.val) hmask
  rw [Nat.testBit_and, hfalse, Bool.false_and, testBit_coordMask a ha] at htb
  exact Bool.noConfusion htb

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

private theorem output_gate_eval_witness {C : BoolCircuit 513 256} (hC : SolvesSecpExact C)
    {j : Fin 256} {u : Fin C.size} (hu : C.outputs j = Wire.gate u)
    {w : ℕ × ℕ × ℕ} (hw : w ∈ witnesses2) :
    (C.program.lines u).eval Boolean.interpretation
        (encodeSecpPoint ((w.1 : ZMod n) • gen))
        (C.program.eval Boolean.interpretation (encodeSecpPoint ((w.1 : ZMod n) • gen))) =
      w.1.testBit j.val ∧
    ∀ k : Fin 513,
      encodeSecpPoint ((w.1 : ZMod n) • gen) k = (packPtBits w.2.1 w.2.2).testBit k.val := by
  rcases w with ⟨x, ax, ay⟩
  have hchk : checkWitness (x, ax, ay) = true := List.all_eq_true.mp witnesses2_valid _ hw
  obtain ⟨hlo, hhi, _, _, hbits⟩ := witness_represents_point hchk
  refine ⟨?_, hbits⟩
  have heval := evalBool_eq_encodeNat_of_exact hC hlo hhi
  have hj := congrFun heval j
  simp only [evalBool, Circuit.eval, Function.comp_apply, hu, Program.trace, Wire.elim_gate,
    encodeNat] at hj
  rw [Program.lines_eval]
  exact hj

/-- For every exact `secp256k1` circuit `C`, every output bit `j : Fin 256`, every coordinate bit
`a : Fin 513` (`1 ≤ a.val`), and every target pair `(outBit, inBit) : Bool × Bool`, there exists a
scalar `x : ZMod n` realizing `(evalBool C (encodeSecpPoint (x • gen)) j, encodeSecpPoint (x • gen) a)
= (outBit, inBit)`. -/
theorem exact_output_coord_all_four_patterns {C : BoolCircuit 513 256} (hC : SolvesSecpExact C)
    (j : Fin 256) (a : Fin 513) (ha : 1 ≤ a.val) (outBit inBit : Bool) :
    ∃ x : ZMod n,
      evalBool C (encodeSecpPoint (x • gen)) j = outBit ∧
      encodeSecpPoint (x • gen) a = inBit := by
  obtain ⟨⟨x, ax, ay⟩, hw, hout, hin⟩ := exists_witness_pattern j a ha outBit inBit
  have hchk : checkWitness (x, ax, ay) = true := List.all_eq_true.mp witnesses2_valid _ hw
  obtain ⟨hlo, hhi, _, _, hbits⟩ := witness_represents_point hchk
  refine ⟨(x : ZMod n), ?_, ?_⟩
  · have heval := congrFun (evalBool_eq_encodeNat_of_exact hC hlo hhi) j
    simpa [encodeNat, hout] using heval
  · rw [hbits a, hin]

/-! ## 3. No output gate can directly read any X/Y coordinate input wire -/

/-- No output gate of an exact `secp256k1` circuit can take any X- or Y-coordinate input wire
(`.input a` with `1 ≤ a.val`) as a direct argument. -/
theorem exact_output_gate_no_coord_input {C : BoolCircuit 513 256} (hC : SolvesSecpExact C)
    (j : Fin 256) (u : Fin C.size) (hu : C.outputs j = Wire.gate u)
    (idx : Fin (Boolean.signature.Arity (C.program.lines u).op))
    (a : Fin 513) (ha : 1 ≤ a.val) :
    (C.program.lines u).wires idx ≠ Wire.input a := by
  suffices h : ∀ (line : Line Boolean.signature 513 C.size),
      line = C.program.lines u →
      ∀ (idx : Fin (Boolean.signature.Arity line.op)),
        line.wires idx ≠ Wire.input a from h (C.program.lines u) rfl idx
  rintro ⟨op, wires⟩ hline idx hwire
  dsimp only at hwire
  cases op with
  | const _ => exact Fin.elim0 idx
  | not =>
    have hidx0 : idx = 0 := Subsingleton.elim idx 0
    subst hidx0
    obtain ⟨w, hw, hout, hin⟩ := exists_witness_pattern j a ha true true
    obtain ⟨heval, hbits⟩ := output_gate_eval_witness hC hu hw
    rw [← hline] at heval
    simp only [Line.eval, Boolean.interpretation, Function.comp_apply, hwire, Wire.elim_input,
      hbits a, hin, Bool.not_true, hout] at heval
    exact Bool.noConfusion heval
  | and =>
    obtain ⟨w, hw, hout, hin⟩ := exists_witness_pattern j a ha true false
    obtain ⟨heval, hbits⟩ := output_gate_eval_witness hC hu hw
    rw [← hline] at heval
    simp only [Line.eval, Boolean.interpretation, Function.comp_apply, hout] at heval
    have hidx : idx = 0 ∨ idx = 1 := by
      rcases idx with ⟨v, hv⟩
      change v < 2 at hv
      have hv' : v = 0 ∨ v = 1 := by omega
      rcases hv' with rfl | rfl
      · left; rfl
      · right; rfl
    rcases hidx with rfl | rfl
    · rw [hwire, Wire.elim_input, hbits a, hin, Bool.false_and] at heval
      exact Bool.noConfusion heval
    · rw [hwire, Wire.elim_input, hbits a, hin, Bool.and_false] at heval
      exact Bool.noConfusion heval
  | or =>
    obtain ⟨w, hw, hout, hin⟩ := exists_witness_pattern j a ha false true
    obtain ⟨heval, hbits⟩ := output_gate_eval_witness hC hu hw
    rw [← hline] at heval
    simp only [Line.eval, Boolean.interpretation, Function.comp_apply, hout] at heval
    have hidx : idx = 0 ∨ idx = 1 := by
      rcases idx with ⟨v, hv⟩
      change v < 2 at hv
      have hv' : v = 0 ∨ v = 1 := by omega
      rcases hv' with rfl | rfl
      · left; rfl
      · right; rfl
    rcases hidx with rfl | rfl
    · rw [hwire, Wire.elim_input, hbits a, hin, Bool.true_or] at heval
      exact Bool.noConfusion heval
    · rw [hwire, Wire.elim_input, hbits a, hin, Bool.or_true] at heval
      exact Bool.noConfusion heval

/-! ## 4. Unconditional `C.size ≥ 384` lower bound for exact `secp256k1` circuits -/

/-- Any input `a` in the support of a gate wire `.gate u` must be directly read as an argument wire
by some gate line `v` in the program. -/
private theorem mem_wireSupport_gate_exists_line_input {σ : Signature} {m s : ℕ}
    (P : Program σ m s) (u : Fin s) (a : Fin m)
    (ha : a ∈ P.wireSupport (Wire.gate u)) :
    ∃ (v : Fin s) (idx : Fin (σ.Arity (P.lines v).op)),
      (P.lines v).wires idx = Wire.input a := by
  induction P with
  | empty => exact Fin.elim0 u
  | @gate g P line ih =>
    cases u using Fin.lastCases with
    | last =>
      rw [Program.wireSupport_gate_last, Line.mem_inputSupport] at ha
      rcases ha with ⟨idx, hidx⟩
      cases hw : line.wires idx with
      | input b =>
        rw [hw, Program.wireSupport_input, Finset.mem_singleton] at hidx
        subst hidx
        refine ⟨Fin.last g, ?_⟩
        rw [Program.lines_gate_last]
        exact ⟨idx, by simp [hw]⟩
      | gate w =>
        rw [hw] at hidx
        obtain ⟨v, idx', hv⟩ := ih w hidx
        refine ⟨v.castSucc, ?_⟩
        rw [Program.lines_gate_castSucc]
        exact ⟨idx', by simp [hv]⟩
    | cast u' =>
      change a ∈ (P.gate line).wireSupport (Wire.gate u').castSucc at ha
      rw [Program.wireSupport_gate_castSucc] at ha
      obtain ⟨v, idx', hv⟩ := ih u' ha
      refine ⟨v.castSucc, ?_⟩
      rw [Program.lines_gate_castSucc]
      exact ⟨idx', by simp [hv]⟩

private theorem card_biUnion_le_mul {α β : Type*} [DecidableEq α] [DecidableEq β]
    (s : Finset α) (f : α → Finset β) (k : ℕ) (hk : ∀ x ∈ s, (f x).card ≤ k) :
    (s.biUnion f).card ≤ k * s.card := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.biUnion_insert, Finset.card_insert_of_notMem ha]
    have h1 : (f a ∪ s.biUnion f).card ≤ (f a).card + (s.biUnion f).card :=
      Finset.card_union_le (f a) (s.biUnion f)
    have h2 : (f a).card ≤ k := hk a (Finset.mem_insert_self a s)
    have h3 : (s.biUnion f).card ≤ k * s.card :=
      ih (fun x hx => hk x (Finset.mem_insert_of_mem hx))
    have hmul : k * (s.card + 1) = k * s.card + k := Nat.mul_succ k s.card
    omega

private def lineDirectInputs {m s : ℕ} (line : Line Boolean.signature m s) : Finset (Fin m) :=
  Finset.univ.biUnion fun idx : Fin (Boolean.signature.Arity line.op) =>
    match line.wires idx with
    | Wire.input a => {a}
    | Wire.gate _ => ∅

private theorem card_lineDirectInputs_le_two {m s : ℕ} (line : Line Boolean.signature m s) :
    (lineDirectInputs line).card ≤ 2 := by
  unfold lineDirectInputs
  have h1 :
      (Finset.univ.biUnion fun idx : Fin (Boolean.signature.Arity line.op) =>
        match line.wires idx with
        | Wire.input a => ({a} : Finset (Fin m))
        | Wire.gate _ => ∅).card ≤
      1 * (Finset.univ : Finset (Fin (Boolean.signature.Arity line.op))).card := by
    apply card_biUnion_le_mul
    intro idx _
    cases line.wires idx <;> simp
  rw [one_mul, Finset.card_univ, Fintype.card_fin] at h1
  have har : Boolean.signature.Arity line.op ≤ 2 := by cases line.op <;> simp
  omega

private theorem mem_lineDirectInputs_of_wire {m s : ℕ} (line : Line Boolean.signature m s)
    (idx : Fin (Boolean.signature.Arity line.op)) (a : Fin m)
    (h : line.wires idx = Wire.input a) :
    a ∈ lineDirectInputs line := by
  unfold lineDirectInputs
  rw [Finset.mem_biUnion]
  exact ⟨idx, Finset.mem_univ idx, by simp [h]⟩

/-- **Unconditional non-generic gate-count lower bound (`≥ 384` gates) for exact `secp256k1`
circuits:**
Every De Morgan fan-in-2 Boolean circuit solving `secp256k1` ECDLP on all inputs MUST have at
least `384` gates (`384 ≤ C.size`): `256` distinct output gates plus at least `128` distinct
non-output internal gates reading the `≥ 255` coordinate input bits. -/
theorem secp256k1_exact_size_ge_384 (C : BoolCircuit 513 256) (hC : SolvesSecpExact C) :
    384 ≤ C.size := by
  have hgate : ∀ j : Fin 256, ∃ u : Fin C.size, C.outputs j = Wire.gate u := by
    intro j
    cases hw : C.outputs j with
    | input k => exact absurd hw (exact_output_ne_input hC j k)
    | gate u => exact ⟨u, rfl⟩
  choose g hg using hgate
  have hginj : Function.Injective g := by
    intro i j hij
    apply exact_outputs_injective hC
    rw [hg i, hg j, hij]
  let O : Finset (Fin C.size) := Finset.univ.image g
  let I : Finset (Fin C.size) := Finset.univ.filter (fun u => u ∉ O)
  have hO_card : O.card = 256 := by
    rw [Finset.card_image_of_injective _ hginj, Finset.card_univ, Fintype.card_fin]
  have hOI_disj : Disjoint O I := by
    rw [Finset.disjoint_left]
    intro u hu hI
    exact (Finset.mem_filter.mp hI).2 hu
  have hOI_union : O ∪ I = Finset.univ := by
    ext u
    simp only [I, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
    by_cases h : u ∈ O <;> simp [h]
  have hsum_card : O.card + I.card = C.size := by
    rw [← Finset.card_union_of_disjoint hOI_disj, hOI_union, Finset.card_univ, Fintype.card_fin]
  let coordSup : Finset (Fin 513) := C.inputSupport.erase ⟨0, by decide⟩
  have hcoord_card : 255 ≤ coordSup.card := by
    have hsup : 256 ≤ C.inputSupport.card := secp256k1_exact_inputSupport_ge_256 C hC
    have herase : C.inputSupport.card - 1 ≤ coordSup.card := Finset.pred_card_le_card_erase
    omega
  have hsub : coordSup ⊆ I.biUnion (fun v => lineDirectInputs (C.program.lines v)) := by
    intro a ha
    have ha_ne0 : a ≠ ⟨0, by decide⟩ := (Finset.mem_erase.mp ha).1
    have ha_pos : 1 ≤ a.val := by
      have hne : a.val ≠ 0 := fun h0 => ha_ne0 (Fin.ext h0)
      omega
    have ha_sup : a ∈ C.inputSupport := (Finset.mem_erase.mp ha).2
    obtain ⟨j, hj⟩ := Circuit.mem_inputSupport.mp ha_sup
    rw [hg j] at hj
    obtain ⟨v, idx, hv⟩ := mem_wireSupport_gate_exists_line_input C.program (g j) a hj
    have hv_not_O : v ∉ O := by
      intro hvO
      rcases Finset.mem_image.mp hvO with ⟨j', _, rfl⟩
      exact exact_output_gate_no_coord_input hC j' (g j') (hg j') idx a ha_pos hv
    rw [Finset.mem_biUnion]
    exact ⟨v, Finset.mem_filter.mpr ⟨Finset.mem_univ v, hv_not_O⟩,
      mem_lineDirectInputs_of_wire (C.program.lines v) idx a hv⟩
  have hbound : coordSup.card ≤ 2 * I.card :=
    le_trans (Finset.card_le_card hsub)
      (card_biUnion_le_mul I (fun v => lineDirectInputs (C.program.lines v)) 2
        (fun v _ => card_lineDirectInputs_le_two (C.program.lines v)))
  omega

/-! ## 5. Unconditional `C.depth ≥ 2` lower bound for exact `secp256k1` circuits -/

private theorem program_depths_pos {σ : Signature} {m g : ℕ} (P : Program σ m g) (i : Fin g) :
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

private theorem line_depth_ge_two_of_gate_wire {σ : Signature} {m g : ℕ}
    (P : Program σ m g) (line : Line σ m g)
    (idx : Fin (σ.Arity line.op)) (h : Fin g) (hw : line.wires idx = Wire.gate h) :
    2 ≤ line.depth P.wireDepths := by
  by_contra hlt
  have hle1 : line.depth P.wireDepths ≤ 0 + 1 := by omega
  have hall := (line.depth_le_add_one_iff P.wireDepths (d := 0)).mp hle1
  have h0 : P.wireDepths (line.wires idx) ≤ 0 := hall idx
  rw [hw, Program.wireDepths_gateWire] at h0
  have hpos := program_depths_pos P h
  omega

private theorem program_depths_ge_two_of_line_gate {σ : Signature} {m s : ℕ}
    (P : Program σ m s) (u : Fin s)
    (idx : Fin (σ.Arity (P.lines u).op)) (h : Fin s)
    (hw : (P.lines u).wires idx = Wire.gate h) :
    2 ≤ P.depths u := by
  induction P with
  | empty => exact Fin.elim0 u
  | @gate g P line ih =>
    cases u using Fin.lastCases with
    | last =>
      rw [Program.depths_gate_last]
      have hgate_arg : ∃ (idx' : Fin (σ.Arity line.op)) (h' : Fin g),
          line.wires idx' = Wire.gate h' := by
        have hcur : ∃ (idx' : Fin (σ.Arity ((P.gate line).lines (Fin.last g)).op)) (h' : Fin (g + 1)),
            ((P.gate line).lines (Fin.last g)).wires idx' = Wire.gate h' := ⟨idx, h, hw⟩
        rw [Program.lines_gate_last] at hcur
        rcases hcur with ⟨idx', h', h'w⟩
        change Wire.Renaming.castSucc (line.wires idx') = Wire.gate h' at h'w
        cases hwire : line.wires idx' with
        | input _ => rw [hwire] at h'w; cases h'w
        | gate w => exact ⟨idx', w, hwire⟩
      rcases hgate_arg with ⟨idx', h', h'w⟩
      exact line_depth_ge_two_of_gate_wire P line idx' h' h'w
    | cast u' =>
      rw [Program.depths_gate_castSucc]
      have hgate_arg : ∃ (idx' : Fin (σ.Arity (P.lines u').op)) (h' : Fin g),
          (P.lines u').wires idx' = Wire.gate h' := by
        have hcur : ∃ (idx' : Fin (σ.Arity ((P.gate line).lines u'.castSucc).op)) (h' : Fin (g + 1)),
            ((P.gate line).lines u'.castSucc).wires idx' = Wire.gate h' := ⟨idx, h, hw⟩
        rw [Program.lines_gate_castSucc] at hcur
        rcases hcur with ⟨idx', h', h'w⟩
        change Wire.Renaming.castSucc ((P.lines u').wires idx') = Wire.gate h' at h'w
        cases hwire : (P.lines u').wires idx' with
        | input _ => rw [hwire] at h'w; cases h'w
        | gate w => exact ⟨idx', w, hwire⟩
      rcases hgate_arg with ⟨idx', h', h'w⟩
      exact ih u' idx' h' h'w

/-- Every single output bit `j : Fin 256` of an exact `secp256k1` circuit has depth at least `2`. -/
theorem secp256k1_exact_every_output_depth_ge_two (C : BoolCircuit 513 256)
    (hC : SolvesSecpExact C) (j : Fin 256) :
    2 ≤ C.outputDepths j := by
  cases hw : C.outputs j with
  | input k => exact absurd hw (exact_output_ne_input hC j k)
  | gate u =>
    have hhas_gate : ∃ (idx : Fin (Boolean.signature.Arity (C.program.lines u).op))
        (h : Fin C.size), (C.program.lines u).wires idx = Wire.gate h := by
      by_contra hno_gate
      have hall_in0 : ∀ idx : Fin (Boolean.signature.Arity (C.program.lines u).op),
          (C.program.lines u).wires idx = Wire.input ⟨0, by decide⟩ := by
        intro idx
        cases hwi : (C.program.lines u).wires idx with
        | gate h => exact absurd ⟨idx, h, hwi⟩ hno_gate
        | input a =>
          by_cases ha0 : a.val = 0
          · have ha_eq : a = ⟨0, by decide⟩ := Fin.ext ha0
            rw [ha_eq]
          · exact absurd hwi (exact_output_gate_no_coord_input hC j u hw idx a (by omega))
      obtain ⟨w₁, hw₁, ht₁, _⟩ := exists_witness_pattern j ⟨1, by decide⟩ (by decide) true true
      obtain ⟨w₂, hw₂, ht₂, _⟩ := exists_witness_pattern j ⟨1, by decide⟩ (by decide) false true
      obtain ⟨heval₁, hbits₁⟩ := output_gate_eval_witness hC hw hw₁
      obtain ⟨heval₂, hbits₂⟩ := output_gate_eval_witness hC hw hw₂
      have hbit0₁ : encodeSecpPoint ((w₁.1 : ZMod n) • gen) ⟨0, by decide⟩ = true := by
        rw [hbits₁ ⟨0, by decide⟩, testBit_packPtBits_zero]
      have hbit0₂ : encodeSecpPoint ((w₂.1 : ZMod n) • gen) ⟨0, by decide⟩ = true := by
        rw [hbits₂ ⟨0, by decide⟩, testBit_packPtBits_zero]
      have hargs_eq :
          (Wire.elim (encodeSecpPoint ((w₁.1 : ZMod n) • gen))
            (C.program.eval Boolean.interpretation (encodeSecpPoint ((w₁.1 : ZMod n) • gen))) ∘
            (C.program.lines u).wires) =
          (Wire.elim (encodeSecpPoint ((w₂.1 : ZMod n) • gen))
            (C.program.eval Boolean.interpretation (encodeSecpPoint ((w₂.1 : ZMod n) • gen))) ∘
            (C.program.lines u).wires) := by
        funext idx
        simp only [Function.comp_apply, hall_in0 idx, Wire.elim_input, hbit0₁, hbit0₂]
      have hline_eq :
          (C.program.lines u).eval Boolean.interpretation
            (encodeSecpPoint ((w₁.1 : ZMod n) • gen))
            (C.program.eval Boolean.interpretation (encodeSecpPoint ((w₁.1 : ZMod n) • gen))) =
          (C.program.lines u).eval Boolean.interpretation
            (encodeSecpPoint ((w₂.1 : ZMod n) • gen))
            (C.program.eval Boolean.interpretation (encodeSecpPoint ((w₂.1 : ZMod n) • gen))) := by
        unfold Line.eval
        rw [hargs_eq]
      rw [heval₁, heval₂, ht₁, ht₂] at hline_eq
      exact Bool.noConfusion hline_eq
    rcases hhas_gate with ⟨idx, h, hwg⟩
    have hdepth_u : 2 ≤ C.program.depths u :=
      program_depths_ge_two_of_line_gate C.program u idx h hwg
    simp only [Circuit.outputDepths, Function.comp_apply, hw, Program.wireDepths_gateWire]
    exact hdepth_u

/-- **Unconditional non-generic depth lower bound (`≥ 2`) for exact `secp256k1` circuits:**
Every De Morgan fan-in-2 Boolean circuit solving `secp256k1` ECDLP on all inputs has depth at
least `2` (`2 ≤ C.depth`). -/
theorem secp256k1_exact_depth_ge_two (C : BoolCircuit 513 256) (hC : SolvesSecpExact C) :
    2 ≤ C.depth :=
  le_trans (secp256k1_exact_every_output_depth_ge_two C hC ⟨0, by decide⟩)
    (Circuit.outputDepths_le_depth C ⟨0, by decide⟩)

end RhoFloor.CircuitFloor2
