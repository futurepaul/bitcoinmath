module

public import RhoFloor.GateElimSharp

/-!
# Concrete `secp256k1` Circuit Push: Depth `≥ 3` on All 256 Output Bits & Unconditional `392 ≤ C.size`

This module pushes the unconditional non-generic lower bounds directly inside the concrete
Blank Center (`C : BoolCircuit 513 256`, `SolvesSecpExact C`) strictly past both
`RhoFloor.CircuitFloor2` (`384 ≤ C.size`, `∀ j, 2 ≤ C.outputDepths j`) and
`RhoFloor.GateElimSharp` (`3 ≤ C.outputDepths 0` on bit `0` alone; note that `Cslib`'s
`Circuit.outputDepths` counts unary `.not` gates as `+1` depth):

1. **Part 1 — Unconditional Depth `≥ 3` on EVERY Output Bit & Output-Child Structure:**
   * Kernel-verifies a `120`-point pure affine-doubling chain `P_{t+1} = 2 • P_t` on Bitcoin's
     `secp256k1` (`dblStart • G`, with every scalar `k_t` in `[2^256 - n, n)`) using a single
     `jacSMul` base verification plus `119` zero-inversion affine doubling checks.
   * Uses `131,072`-bit GMP-backed `Nat` outer-product masks (`outerProdPow 8`) to kernel-verify
     via `by decide` (with zero `native_decide`) that all `256 × 512 × 512` triples `(j, a, b)`
     are covered for both `(bit j = true, bit a = false, bit b = false)` and
     `(bit j = false, bit a = true, bit b = true)`, plus all `256 × 512` single-coordinate pairs
     `(bit j = true, bit a = true)` and `(bit j = false, bit a = false)`.
   * Proves `secp256k1_exact_output_child_depth_ge_two_or_const`: for every output bit `j : Fin 256`
     (`C.outputs j = .gate u`), EVERY argument wire `w` of `u` either has `2 ≤ C.program.wireDepths w`
     (hence is a non-output gate `v` of depth `≥ 2`), or is semantically constant on affine points
     (`true` if `u` is `.and`, `false` if `u` is `.or`).
   * Concludes `secp256k1_exact_every_output_depth_ge_three` /
     `secp256k1_exact_depth_ge_three_all_outputs`:
     **`∀ j : Fin 256, 3 ≤ C.outputDepths j`**.

2. **Part 2 — Unconditional Concrete Gate Floor `392 ≤ C.size` & Layer Refinements:**
   * Upgrades `CircuitFloor2`'s `255` coordinate-input bound to **`256 ≤ (C.inputSupport.erase 0).card`**
     (`secp256k1_exact_coordSupport_ge_256`, since `2^255 < n - 1` nonzero affine points all share
     infinity-flag bit `0 = true`).
   * Partitions `Fin C.size` into pairwise disjoint `outputGates C` (`card = 256`),
     `internalDepthOneGates C` (`D₁`), and `internalDepthGeTwoGates C` (`D₂`).
   * Proves the exact distinct-output pigeonhole **`256 ≤ |D₂|² + |D₂|`**
     (`secp256k1_exact_internalDepthGeTwo_sq_add_ge_256`) by injecting `Fin 256` into
     `(D₂ ×ˢ D₂) ⊕ D₂` (diagonal = identity, upper triangle = `AND`, lower triangle = `OR`,
     right summand = `NOT`), forcing **`16 ≤ |D₂|`** (`secp256k1_exact_internalDepthGeTwo_ge_16`).
   * Combines `16 ≤ |D₂|` with the layer input-reading capacity bound
     `256 + |D₁_unary| + |D₂_pure| ≤ 2 * |D₁| + |D₂|` (`secp256k1_exact_layer_input_capacity`) to
     prove unconditionally:
     * **`784 + |D₁_unary| + |D₂_pure| ≤ 2 * C.size`** (`secp256k1_exact_size_ge_392_add_pure_and_unary`),
     * **`784 + |D₂_pure| ≤ 2 * C.size`** (`secp256k1_exact_size_ge_392_add_pure`),
     * **`784 + (internalUnaryGates C).card ≤ 2 * C.size`** (`secp256k1_exact_size_ge_392_add_unary`),
     * **`392 ≤ C.size`** (`secp256k1_exact_size_ge_392`).
-/

@[expose] public section

set_option maxRecDepth 32768
set_option exponentiation.threshold 600

namespace RhoFloor.ConcreteCircuitPush

open Cslib.Circuits
open RhoFloor.Secp256k1
open RhoFloor.CircuitDefs
open RhoFloor.CircuitEdge
open RhoFloor.CircuitFloor2
open RhoFloor.GateElimFloor
open RhoFloor.GateElimSharp

/-! ## 1. `Cslib` `Program` Depth & Wire Primitives -/

private theorem program_depths_pos_push {σ : Signature} {m g : ℕ}
    (P : Program σ m g) (i : Fin g) :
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

private theorem line_has_wire_transport_push {σ : Signature} {m g : ℕ}
    {l₁ l₂ : Line σ m g} (h : l₁ = l₂) {w : Wire m g}
    (hex : ∃ idx : Fin (σ.Arity l₁.op), l₁.wires idx = w) :
    ∃ idx : Fin (σ.Arity l₂.op), l₂.wires idx = w := by
  subst h; exact hex

private theorem wire_renaming_castSucc_eq_push {m g : ℕ} (w : Wire m g) :
    Wire.Renaming.castSucc w = w.castSucc := by
  cases w <;> rfl

private theorem program_wireDepths_le_of_lines_push {σ : Signature} {m s : ℕ}
    (P : Program σ m s) (u : Fin s) (idx : Fin (σ.Arity (P.lines u).op)) :
    P.wireDepths ((P.lines u).wires idx) + 1 ≤ P.depths u := by
  induction P with
  | empty => exact Fin.elim0 u
  | @gate g P line ih =>
      cases u using Fin.lastCases with
      | last =>
          rw [Program.depths_gate_last]
          have hcur : ∃ idx' : Fin (σ.Arity line.op),
              ((P.gate line).lines (Fin.last g)).wires idx = (line.wires idx').castSucc := by
            obtain ⟨idx', h'⟩ :=
              line_has_wire_transport_push (Program.lines_gate_last P line) ⟨idx, rfl⟩
            exact ⟨idx', h'.symm.trans (wire_renaming_castSucc_eq_push (line.wires idx'))⟩
          rcases hcur with ⟨idx', h'⟩
          rw [h', Program.wireDepths_gate_castSucc]
          have hpos : 0 < line.depth P.wireDepths := Line.depth_pos line P.wireDepths
          have hall := (Line.depth_le_add_one_iff line P.wireDepths
            (d := line.depth P.wireDepths - 1)).mp (by omega)
          have hle := hall idx'
          omega
      | cast u' =>
          rw [Program.depths_gate_castSucc]
          have hcur : ∃ idx' : Fin (σ.Arity (P.lines u').op),
              ((P.gate line).lines u'.castSucc).wires idx = ((P.lines u').wires idx').castSucc := by
            obtain ⟨idx', h'⟩ :=
              line_has_wire_transport_push (Program.lines_gate_castSucc P line u') ⟨idx, rfl⟩
            exact ⟨idx', h'.symm.trans (wire_renaming_castSucc_eq_push ((P.lines u').wires idx'))⟩
          rcases hcur with ⟨idx', h'⟩
          rw [h', Program.wireDepths_gate_castSucc]
          exact ih u' idx'

private theorem wire_eq_input_of_wireDepths_zero_push {σ : Signature} {m s : ℕ}
    (P : Program σ m s) (w : Wire m s) (hw : P.wireDepths w = 0) :
    ∃ a : Fin m, w = Wire.input a := by
  cases w with
  | input a => exact ⟨a, rfl⟩
  | gate v =>
      rw [Program.wireDepths_gateWire] at hw
      have hpos := program_depths_pos_push P v
      omega

private theorem exists_gate_wire_of_depth_ge_two_push {σ : Signature} {m s : ℕ}
    (P : Program σ m s) (v : Fin s) (hd : 2 ≤ P.depths v) :
    ∃ (idx : Fin (σ.Arity (P.lines v).op)) (w : Fin s),
      (P.lines v).wires idx = Wire.gate w := by
  induction P with
  | empty => exact Fin.elim0 v
  | @gate g P line ih =>
      cases v using Fin.lastCases with
      | last =>
          rw [Program.depths_gate_last] at hd
          have hex : ∃ (idx : Fin (σ.Arity line.op)) (w : Fin g), line.wires idx = Wire.gate w := by
            by_contra hnone
            have hall0 : ∀ idx : Fin (σ.Arity line.op), P.wireDepths (line.wires idx) ≤ 0 := by
              intro idx
              cases hw : line.wires idx with
              | input a => simp [Program.wireDepths]
              | gate w => exact absurd ⟨idx, w, hw⟩ hnone
            have hle1 : line.depth P.wireDepths ≤ 0 + 1 :=
              (Line.depth_le_add_one_iff line P.wireDepths (d := 0)).mpr hall0
            omega
          rcases hex with ⟨idx, w, hw⟩
          have hcur : ∃ idx' : Fin (σ.Arity ((P.gate line).lines (Fin.last g)).op),
              ((P.gate line).lines (Fin.last g)).wires idx' = Wire.gate w.castSucc := by
            rw [Program.lines_gate_last]
            exact ⟨idx, by simp [hw, Wire.Renaming.castSucc]⟩
          rcases hcur with ⟨idx', h'⟩
          exact ⟨idx', w.castSucc, h'⟩
      | cast v' =>
          rw [Program.depths_gate_castSucc] at hd
          obtain ⟨idx, w, hw⟩ := ih v' hd
          have hcur : ∃ idx' : Fin (σ.Arity ((P.gate line).lines v'.castSucc).op),
              ((P.gate line).lines v'.castSucc).wires idx' = Wire.gate w.castSucc := by
            rw [Program.lines_gate_castSucc]
            exact ⟨idx, by simp [hw, Wire.Renaming.castSucc]⟩
          rcases hcur with ⟨idx', h'⟩
          exact ⟨idx', w.castSucc, h'⟩

/-- Exact 6-way classification of any depth-`≤ 1` wire on `Fin 513 → Bool` inputs whose
affine-flag bit `0` is `true`. -/
private inductive Depth1AffineClassPush {s : ℕ} (P : Program Boolean.signature 513 s)
    (w : Wire 513 s) : Prop where
  | constFalse (h : ∀ inp : Fin 513 → Bool, inp ⟨0, by decide⟩ = true →
      P.trace Boolean.interpretation inp w = false)
  | constTrue (h : ∀ inp : Fin 513 → Bool, inp ⟨0, by decide⟩ = true →
      P.trace Boolean.interpretation inp w = true)
  | posCoord (a : Fin 513) (ha : 1 ≤ a.val)
      (h : ∀ inp : Fin 513 → Bool, inp ⟨0, by decide⟩ = true →
        P.trace Boolean.interpretation inp w = inp a)
  | negCoord (a : Fin 513) (ha : 1 ≤ a.val)
      (h : ∀ inp : Fin 513 → Bool, inp ⟨0, by decide⟩ = true →
        P.trace Boolean.interpretation inp w = !(inp a))
  | andCoords (a b : Fin 513) (ha : 1 ≤ a.val) (hb : 1 ≤ b.val)
      (h : ∀ inp : Fin 513 → Bool, inp ⟨0, by decide⟩ = true →
        P.trace Boolean.interpretation inp w = (inp a && inp b))
  | orCoords (a b : Fin 513) (ha : 1 ≤ a.val) (hb : 1 ≤ b.val)
      (h : ∀ inp : Fin 513 → Bool, inp ⟨0, by decide⟩ = true →
        P.trace Boolean.interpretation inp w = (inp a || inp b))

private theorem depth_le_one_wire_classify_push {s : ℕ}
    (P : Program Boolean.signature 513 s) (w : Wire 513 s) (hd : P.wireDepths w ≤ 1) :
    Depth1AffineClassPush P w := by
  cases w with
  | input a =>
      by_cases ha0 : a.val = 0
      · have ha : a = ⟨0, by decide⟩ := Fin.ext ha0
        exact .constTrue (fun inp h0 => by change inp a = true; rw [ha, h0])
      · exact .posCoord a (by omega) (fun _ _ => rfl)
  | gate v =>
      rw [Program.wireDepths_gateWire] at hd
      have harg_in : ∀ idx : Fin (Boolean.signature.Arity (P.lines v).op),
          ∃ a : Fin 513, (P.lines v).wires idx = Wire.input a := by
        intro idx
        have hle := program_wireDepths_le_of_lines_push P v idx
        exact wire_eq_input_of_wireDepths_zero_push P _ (by omega)
      rcases hlv : P.lines v with ⟨opv, wiresv⟩
      have harg_in' : ∀ idx : Fin (Boolean.signature.Arity opv),
          ∃ a : Fin 513, wiresv idx = Wire.input a := by
        intro idx
        obtain ⟨idx', h'⟩ := line_has_wire_transport_push hlv.symm ⟨idx, rfl⟩
        obtain ⟨a, ha⟩ := harg_in idx'
        dsimp only at h'
        exact ⟨a, h'.symm.trans ha⟩
      have hev_v : ∀ inp : Fin 513 → Bool,
          P.trace Boolean.interpretation inp (.gate v) =
            Line.eval ⟨opv, wiresv⟩ Boolean.interpretation inp (P.eval Boolean.interpretation inp) := by
        intro inp
        rw [Program.trace_gateWire, Program.gateFunction_apply, ← Program.lines_eval, hlv]
      cases opv with
      | const c =>
          cases c
          · exact .constFalse (fun inp _ => by rw [hev_v inp]; rfl)
          · exact .constTrue (fun inp _ => by rw [hev_v inp]; rfl)
      | not =>
          obtain ⟨a, ha⟩ := harg_in' 0
          by_cases ha0 : a.val = 0
          · have haeq : a = ⟨0, by decide⟩ := Fin.ext ha0
            exact .constFalse (fun inp h0 => by
              rw [hev_v inp]
              simp only [Line.eval, Boolean.interpretation, Function.comp_apply, ha, Wire.elim_input]
              rw [haeq, h0]; rfl)
          · exact .negCoord a (by omega) (fun inp _ => by
              rw [hev_v inp]
              simp [Line.eval, Boolean.interpretation, ha])
      | and =>
          obtain ⟨a, ha⟩ := harg_in' 0
          obtain ⟨b, hb⟩ := harg_in' 1
          have hev_and : ∀ inp, P.trace Boolean.interpretation inp (.gate v) = (inp a && inp b) := by
            intro inp; rw [hev_v inp]
            simp [Line.eval, Boolean.interpretation, ha, hb]
          by_cases ha0 : a.val = 0
          · have haeq : a = ⟨0, by decide⟩ := Fin.ext ha0
            by_cases hb0 : b.val = 0
            · have hbeq : b = ⟨0, by decide⟩ := Fin.ext hb0
              exact .constTrue (fun inp h0 => by rw [hev_and inp, haeq, hbeq, h0]; rfl)
            · exact .posCoord b (by omega) (fun inp h0 => by rw [hev_and inp, haeq, h0]; rfl)
          · by_cases hb0 : b.val = 0
            · have hbeq : b = ⟨0, by decide⟩ := Fin.ext hb0
              exact .posCoord a (by omega) (fun inp h0 => by
                rw [hev_and inp, hbeq, h0, Bool.and_true])
            · exact .andCoords a b (by omega) (by omega) (fun inp _ => hev_and inp)
      | or =>
          obtain ⟨a, ha⟩ := harg_in' 0
          obtain ⟨b, hb⟩ := harg_in' 1
          have hev_or : ∀ inp, P.trace Boolean.interpretation inp (.gate v) = (inp a || inp b) := by
            intro inp; rw [hev_v inp]
            simp [Line.eval, Boolean.interpretation, ha, hb]
          by_cases ha0 : a.val = 0
          · have haeq : a = ⟨0, by decide⟩ := Fin.ext ha0
            exact .constTrue (fun inp h0 => by rw [hev_or inp, haeq, h0]; rfl)
          · by_cases hb0 : b.val = 0
            · have hbeq : b = ⟨0, by decide⟩ := Fin.ext hb0
              exact .constTrue (fun inp h0 => by rw [hev_or inp, hbeq, h0, Bool.or_true])
            · exact .orCoords a b (by omega) (by omega) (fun inp _ => hev_or inp)

/-! ## 2. 120-Point Kernel-Verified `secp256k1` Doubling Chain & All-256-Bit Pair Certificates -/

private def dblStart : ℕ :=
  0x84F3CB8E2AEEC266BFCA470B84E8266161F0F2FB80C3E07655E0885253FA5CB2

private def dblChain : List (ℕ × ℕ) :=
  [
    (0x6735D9AF0F4EA11C00DB98456D15732176B6FE22EC206A4BB626F4109FE6691D,
     0x39ABC3DA5266E3C0B2DA57F6A05AFD094F76B393FB0B8CF90B38296B68364F4A),
    (0x233C8F16FC8D218CD613DA582FEA4824F1F6453C7B114A26C41C2E57D7BDB901,
     0x59F9E273B01EBE7087EF493A78DD613ADF6C42074054EBEF49F3E850DCDB64FE),
    (0x1E0679DAF3560B083D474B640B717ED53E9400981C589F0550613DA62F25769E,
     0x9B366B4F6E7AF72F9031AD57900A58E79BE8AECA36139541FEE2E6240437EF35),
    (0xCBC420E63FFB5A77C55CDBEBE1C9C4AAAF291CD744D7752ED9E36F97D43BC210,
     0x4E05CD5BD29AC9397D17D4EB6F8814C163DFCBF70F65EC5763C6B797C3D2B347),
    (0x26321F5217199907674D7FE36F0CB3A5FBA401D73DE0F6A4393CA50F7C40D1E8,
     0x5D1248CDEDD482E3AF27E9FCF7DC7F5A6DC4786FC0FA4CC808BEF64B764AC85E),
    (0x2EB988E1D733E9840D3F244189B7DCC5F69CF492867CAD9F0EAC2A94FC22EFA2,
     0x9A6E969FFC6E063BD6BFB0D1BA72E9C41676984A80A2CA438A8F5C29BEE652E4),
    (0xE962EE4574561A86EEFCFF3A08CE782B8BBC4277C460A151FB16069777445DB7,
     0x8BEB01201B4327F3D2493577283A4925CF44C2BD4EBE0AE03C7D987FEF5CE58D),
    (0xE0E7183464306DBD6FC1B59D9A5E55ABFBFAB979CFC45604E57A2C80D0080ED5,
     0x737022030FFD0B511D3AB122DDB0A4938E5C1AB0FE78CB0DB250920C93498B95),
    (0x2255D51C7291D5AECD42543F0845BE275110885D04B92B611D26F309ED0E7115,
     0xF4778811CFA3B4FE8A9D9E6956E74CC72A24C0BC9195ABA63D8A8D27C2E72978),
    (0x31A4B8C3E66F5CF5243E6FB1CDA460069DDE97D787CCED3099F0E7C4062657BC,
     0xF086818450EA479789AE734A9189EF5E6A69DEC8444A698E5AB1095CCD1E2115),
    (0x208058B35BF3017ED76A6F0B238C437A7264C956B12023A041B160CEA5430BD6,
     0xB01D4CA54C1F4AF3236E505303853C92EB1EAF3E1DDA053DA09AF990F9DEEB7B),
    (0xAD95243EC9E98F097917F13C3792C3A852F474E297407D98765A6EAD8CD5CB6E,
     0x9504D87B4784CBD91F171EFACCCC053B91767FF56B3D485FE068A1DEAD72C36D),
    (0x75F1A184865193B35D46B11619B17772B68EEB61AE82E443E1FDF74224E15C15,
     0xF948E1402B7AD49B2A5A8A6B7DCA90E9C65866DA0280732A30E5C129F869B130),
    (0x70F9327A97587EC12DF30C5F5A72EE8B70CE68761087A19F73A02F36D3DAED39,
     0x5B87AF03957B5CE80CAC61800307B2F453E3AA7F4F1E0A20311DF2CFB157C958),
    (0x15B16519AFF3272F805EB30C20042121983B39AEBC0037F95938844768CB612D,
     0x084796D989B0C92D7D3A0321917A8B8FEFE977883FE6A616AD8C15AAF5115771),
    (0x606299789354B5B103DFFB25B9DEB36D19733A042472CC38979F51884AF659D1,
     0xE739C50E387D2482D92BAFD0338F2D118DD94199F647F6ED54C54E974431AC44),
    (0x0629A3034E5CDCCC5F27C1BC895AC7D267CB41FCB096E9311AF15E159100F820,
     0x1CF39CDF811D70496007F6290E8571F858336744583FCF1427FFBD09819D579E),
    (0x6DD04788369C24259220449B281BE9FE89699DC5EE969C9FCBE8A4298EAA649B,
     0x60E88F0BD5CDB302B38C663CB649135FAA22F8C575F107F932D711F4905B3D07),
    (0xD19007E6B02A10713175285131518D3C097D807CD520AF9B108E964ABC4E1239,
     0xA2979551F8FA850F1DD0A6E130A343A794F1222F42AD4CF0E09900FB8D8946F4),
    (0xC347AD8967CF7CC028668119491D82DFCBBD3E878869BAC7765FBEE035E17412,
     0x8674420BF8DCF99304F5723489AB9B200E256DAD32D348E3FD1F62A4394201F7),
    (0x1CFD5742BCAAC19E02DA4D3C47E122BC663CF576A451E9A70944128F0D152C1D,
     0x0AE42C519295961C3345553C59D6F1F7AFCF6C718EA470FD3C8A27BEC9A50627),
    (0xAB99FFA10C035F996DD568317031488C4DBBACC64B18EDB40A0730222DC8C8B8,
     0x60E05E7F89A0F95F02B0915A10363D23BBD2D1DC36068D8DB7688937FB7E4397),
    (0xE4378CA1ADA7EB7A46F3794FFBA66CF69D8D95404173E91BE1FAC972BBF86394,
     0xC8ED9DA217B32CAE2E83D7EC60C9138FBBE436A94EADABD39E01AA1114845627),
    (0x310DA16D4328CB7FD82E0926F7F6059A496AE2A1AA63CD5519566BD6FF9B060E,
     0x7409B5BE707D53B5DF7F8A716E8ECA55763E40AA0B29B1D5EFA0D2832B8DB7DF),
    (0xBFFA214526E54E7CEDC951D0D428C95723C98D004D78DC3679784B2409F5AE65,
     0xCF91D8F1FD3F28FDA9698C6C96962DE1CE29537B54C68DBD7EF6DE97F2F19B29),
    (0x34C30377A0E37C999F860C96D291C6153839787C777585C40ED12A83954725E3,
     0x639C741FFC20488D53AB93FBD186D51C57DD1E16DE911D88B9623C02ACB0B6E6),
    (0x463D2FE6FE25F175E680CFC58CE221AFB77016ADB01BC9836BA468267505D2BC,
     0x0B13158E9E3153A328A7F8AF5879A584C58E7E3007849687A708A690AC283774),
    (0xE34AC7094B42FE1EFC84B2419D4FD54F06E880FE5D9A5FC94A69E93C66155A8A,
     0x142BCF0CDA1800B65EA11A9829D9732534FAF1840826F7469FA834CD11352C9B),
    (0x5F39812DF5C01D0ABE86B2A493FC9EF1D49820205155498EB2C45B245C3B6FCC,
     0x20D0809E104739242C715236909612B69D5B35C7D20A263B4421CBEAD3F13D0C),
    (0x8C305E7A4D72A6020B4B4C0913588EFAAB1E7918555AC2E6B89238B1B1FB83D4,
     0xD7BC3DB7655A6B68518BE76E29E83CA12A38A997CC1DC69E6784B2ABA114A7AC),
    (0xD13C4F31EE8886CD4C5CD27054B0342D31407FAAF1968C01A52800082E7029C3,
     0xFC40B1F675E8AFDB72834CF16E0CCFE3A5D7E5FEAA8C1E3E3EC70B29707D87A9),
    (0x96D8C26871541ABE4817424B327D800A9448C602858CC797855DB6C2BFF18ED6,
     0x39D5CCB6BBB58E7C58C721D43EAA879087C05D4A79750F2875C2F2973D5F914B),
    (0x86D2047D3F7A42ACF2BE4E0F48BE8A7FEB8CE15B490211B30B9B8D90DDD703B1,
     0x02187D368D36A3CAD841A950860820A8501D217FEE9CF965F3D6FBE87116F5AC),
    (0x0E6E6157073010567C8B16D22FAB0F128035521233223CD19545DD2E9DB51653,
     0xB50CB6FCF44E7C0579168550B3AF801DC5F30AF85113EC14C6B58C04B534609C),
    (0x31C514BB3D8DE60416A9B090FE59EB91DADFCC7F1438A02AE54B6339DE7EC421,
     0x1A4E874A07201AC23EC9C5C757BA65ED0C12E46321F7DEF435EF830F512900FA),
    (0x5538228AFFE55F9C4F62FCA573A15AF39C43A189315DF26B66C0A5082C63D9E6,
     0x8540D2D252974D791FC8FFBE77FE784F7C79A5FCF3540883157FB1D5AB3498DE),
    (0x3367742AC4FE069DDC91CB2CBD9B648D07D1F115B830C9159810298B83EA2CDB,
     0x7759C6137892D74D7E329B07D5460070C254715A3667D2F9BE151C6FC11E6573),
    (0x3A830FE956CFC207097AAC17D4C99FEE05B5279942F3416DB7BCF7165F9F453C,
     0x174A77976D2380DBFF39573D78014477EE49B212500719408CC30773921C91C5),
    (0x60D5C7F153F91A13EA9E57AC8D17C4052767D21D169AF4EAF81C132642C2F22F,
     0x0C79AE69484E629AC1425AACFB9822F4AF3483DF623B2FD2DFB7C255C1D5950C),
    (0x1978F755754B9BD6B5D8A31F17F51AC5A09E778E91C3E1EBF7C877B4DAD91524,
     0x5DA2B711FC2E2071C83A85177E8CDC88E9A9C6365E8FFEC05860794D602FF5BF),
    (0xC9AB25C548DC7610D806B4B74ACF2FEB2018F2BB614D4F3BF51B2597FDA20624,
     0xAF18C30EA2D33AA51A62617319934C758E4EEC39A0DAB437A79269087EDBAF66),
    (0x74723AB191E75244CEA2905DB4FC95C1CEB450B48C849611A50D296DBA8B8A80,
     0x65A1DE17A3AF45C545C0D0051966ED7A05BDEB1CB12CB2A781FBAACA10032659),
    (0x38DC143992C0D5395CBB4B0497A3831A56A1DE9E2B3B43B490422B1EC77ABF7B,
     0x97456504841F8B88902516D9EC2BE5CC5D4CEFB5D578D92210002F04D0FAF742),
    (0x2194FE61811E4CAD48F9B187D20F71120F9F2C716612A51D72D135BEA74703D8,
     0xB08902AC6FE6FB9B579C9F03A79AA9F55A0F62E662A874BBEFAEF3D7ECA4E69D),
    (0x69FB26064C5B4AA1130B76CC9F8C441BE7C4115BD70FD0D994E2B02CE1AC4E21,
     0xF667AAC0B5DE1441B0358389419E493C00DC34C19184388E417B025AFAE27BD0),
    (0x96FDEB0AB334ABC150CDAE8C411051CDD7111A277261EAFA387CF742FBF6CDBF,
     0xF1F0A96B82A71564C105C2F29153CFE347AD8653BD08E6F9A02C533028E588DC),
    (0x4D12D8447603B27574860A05009B4C4876EF6404CC9E4A382FB98D628C59C582,
     0x406C8FD758F9D7EB4A0458CB355BD4FD76DEE4982C9FC83D970E31C9CD257DEE),
    (0xB0C79123C8DC7D4EF6002DC821857182C332B3F7CF916014004E875F786E3693,
     0xD8432DC3F6F772F82331F76C06AF40ECEE7D10D62AF66F74417BCE183F54EB26),
    (0x211BB453F1CA498BA5BD96D9B9F8061B6CD0F8B0EF61E4B87926AF66FC2ACDAA,
     0xFAFA4AA25D99D307D1F3737621F8FEF613F51913DE18CC0ADCA7CCCF678A82A6),
    (0xF622F9DA6ECE4B4D0F55089DE13CA5D19184B927EF6C519EB607127568D90790,
     0x1073545F83CEB1B5E9066A16BA9634E4EA69E9255053A7712055B71334D91423),
    (0x06BF9C2908CFEFEB4FE719F2F2D39D3477AF15403B548A0B2EA88664EC1704B1,
     0x445C0B6E105A065B49F4291C4AB554426703E31CA2BDA0576421E9F3EFE79C4E),
    (0x067B0B1C88CDDB909425F9CFAA21A502DAABBF9331E7AB823C71AA5781D0F559,
     0x5E5F931E8DB2ECD17D0E0F0EF8DF2C3E7465C65372E180C64EABE608E9DF6588),
    (0xBC6EFB99584AFB4EB31991135EAF76443B2D8E1E906C741327CA6AC7CEB01027,
     0x78C8D63ECE0778B3812DFDBCA3FE0572B6FECF85E4100D77F9FB96041724F655),
    (0x8886206C588D76AA821FFA64F509CE4DC9DB1C9BD19C26FC70DE58FECC2C85A3,
     0x1470FCFF26BB1606E645643588EE5DBEA8FAA9618C86C8D1503913D97F25BA8D),
    (0x8056B6D9C694E2119288A4F9FF2EE3486928DBE2B15E66F3B0D340CB160CCF34,
     0xDA5E94902DBF65BD9E110C3C975349A463E015780250F89962A460106EC193AC),
    (0xC9D9CB1AD275489113972F5EA551AE1CF38F472C1829B293A76237F2572BD184,
     0xF534E2F0B0EA090438A865D779B5E92EF1C1E612FF8D630887FE62C12FFF3CC0),
    (0x212C04A4C8C5BD6C88EDDFDE258D94B0009B8260C9F605D6617B96B2855FBE4C,
     0x27973F084635A673D0F7858B0C27FB6D1C13F9CEDCDC5FED4DFA58D722A55823),
    (0xF10DF464A532E7BABA762520F3B1369D34F6098150EDF1D35BDE0A7BAF7B2F9D,
     0xAC1C1FBDB8B55A6C10215F64AE942E09F486A29693CADB9F1EA264EA58D0BD7B),
    (0x281969B4A72F83CBBCC7A0E8EE898DDE430CECEDB740AA0D1E319845456C70FC,
     0xB24AFA0C8059719B29723220B2AB233399CE00E04BD36CDA64060EBC91E982A3),
    (0xB212A508EAD65820AEE7BF1C307C24BE8B7292FB2ADCB063AAEFF25051957193,
     0xD736E8066A6EABEFFDE03259F1A77DA2B1B68EA446B83F72FDFE808862EC8156),
    (0xFB9236A39CB806AB9ECA8A44AD8266E19B22C8A381529F2AA294649C818B8D60,
     0xC82B9FF76436D375EEEA748635CADBB30E2A69C1C8850AFBBA10C19D394C6B8F),
    (0x418FE1707936FB684CC924A8460D7BBCF968BE4F4C6609F2E375484D86C03654,
     0x170DFDD7BBDD0438D51F1EFEED59CA7C2FC0971F015C651F586803F4F8F43BAF),
    (0x048CD02CDBE92A843A81AC968D2C6EAA919CFD3DB712FF87BBB99AC759E67104,
     0x317DC2F270DED11627F2C22646A7CA078E8E4255428F35B77C9792D77B9372BE),
    (0x8CD8E88A0169441A8AFB214A2013D57FA8A3DF2DB569142677433CE1939FFEA1,
     0xE65F0A7478EED756A5F96B6177460D80776B09913DD985248FA2A67FD6D4B6A3),
    (0xB53449BCF3E2028582549980CE0C9415E09F65597DF4F7DA5967E4B22B37E6E5,
     0xCAB06146B291532A8D0938AC2443C8D0B1CFC799EAC07CBE755713366263DFC6),
    (0xFD1F8E4295A428F268602A1332D5DEF22044FC77080A30A938DA7E1A739D335C,
     0xA1A5845E8BBE0696ED38D2F196C5528798576D7B1C8DD946CB0E22097DD3EC17),
    (0x48C31B9570EBBEBC420824A2B137ED239FB0BE5D1A104F614A00CBC138EA33ED,
     0x72FD4FCAB63019E2AA314567A70FA73E0A0FBE741E3A8CC0EA2A8C41B00BD5B3),
    (0x93D9AEF7B966DC5515E96C5E8521D0D10C90FAA1BC20C8BA4CA7E364F71B1107,
     0x273BF326BE82ABB92C4B8A758C549D1EC2480B8D662A4461D8E20D22E154EF77),
    (0x043A91D6463A27C1184DD25A4CCE8F670B505152FFA016BD629D2030B2B69DF7,
     0x3D06BB8A9BA59F92AD9C40C6DC734F3E272901D763B17B5336F0C2BA5260CDF5),
    (0xF126ED36DF234535B69806C9C14FD15855EF54FCB2C4B1DF471D54D1D7BBD486,
     0x9B70A33BA2B697DE981A726A8763B12A63844E1418CC6DC062FAFAD9A62068E2),
    (0xBA163B19AE06C6DEF9FF1E3DD1799B46799BE7C1456EE50EFFFE44F7E68F5CC3,
     0x5CCDA4FD09B61C06D803AC7EDD8A79D7743B9FEEF4034EFE77CBA95022A2BBD1),
    (0x99BDD9876CC3170BCD794D4AF7D5C8AFE7432F24F24789A4AB3BD3C5873F675B,
     0x2A96CD7006F0623181A3A470D66196A176645A4D3F57D45DEFBB00A5CB659DE1),
    (0x9F798D28262C2CF8722BBA26EFD057C16A0FA69E3554A55E300A7811BA1A02D0,
     0xCCE8AEA8BA3002C417F96BF414D871041A3868174B25C12C26BE76CC6DAB5B7D),
    (0x8139F1D8B8B69F75071C110C1EDC4C0D00C568959CA2D5E1DDE73FCDDE29E5AB,
     0x6FB7ABF6661BAD62D14162F21A506219CCAE0B3EA3EA82B247113E374E706F21),
    (0xF61687001FACFD3A4883D6AD1667083B15680753EEBF0298E3086203A02F985B,
     0x130529CACB045F4C797011BE32DFC2123A1D14B9B274730C20A3A441E3418D77),
    (0xE07501F749A1C6BD82D728ABD9AFDF890D3867DEDAC4D998F067EE925D1FF523,
     0xE63BB85CC0E810FBC397FCC084E9A82D3ACFDFA63DE5DAA801F9D778827CC5E0),
    (0xADDBCE9724E771CB3F34CADA549C96DC08E984ED9AE4188A89420C59875A6A06,
     0x0023F5A1756549624308CA9B947C9CA5E4450D9EA666586C5F8099DA35214D4B),
    (0x1137B2D9C92436EDE9F10EAF4BA53AEABEEE4B35E621565065909F9C04266341,
     0xF4BF83C4E27EB58B1AF85CDD3FD844A9B0530AF6DD8AC3566D6D093E3721BBC6),
    (0xD74E59E137657FDFF727A8C5AF30A80AFFCFC29CE9A95588B3F8ED102B5411AA,
     0xBBA4BBD7D09E60B5249EFAC4C08CD9BADFD3BDD7758FBB50A1CB45A3F9A877DB),
    (0x1A6ACC3FA14E251CC38E28959D721C2AEC20BEC24A95B5EECB9BC33534708351,
     0x44DD8428A58342C614F3E7BC78C4975D47C130676C09CD66990875CEED7A5218),
    (0xB320554FB26B67EBB06E92E9B49CEFFD7F9B532F6F295CB1BE3EA6FCDE7ACCF3,
     0x0CBB130157AE2272E4EE929F0B7C85004D3576E5B0FC25FAE31021FA97E8B204),
    (0x1858827C4753C10D5EC5A40C2E95ADA5F49F59E5E4187B3D7ED28E870FC3F09E,
     0xE735311CDDEA17986935F999CC2CEA2481F5F24AA033AEDE5861186B61A42778),
    (0x66A654C5D8B89B56903CE114CDD98B646548FDA1A405683FC9BFCA0EF8CD1439,
     0xD12F81DB9A4F36BEECEE45A9DDCE9EB3F34D01D53A37B6F49859544F3EEEC4E1),
    (0x7A4AB1A7ED0F6BF878957259B79308DF32C5B07A59E0162E19E824E50F71DD50,
     0x7BE24CDA84F4084CE22E7419C98A777CA02B0609EED7E9D060FC5033AB1193C5),
    (0x804B695B0E14B9574533A84F22C6B3E222A3FAE972410FACD64DAD5046DCBB36,
     0x1E31806BD4E564CE0C369730FD1ACA553590E8855FEC52D3C7F33679C6F30071),
    (0x63B0CA7BBC84A4FE2A576D53DF51E09CF36038CD0BE2AEF7CA0C21C2277FB9A9,
     0x819F4507E8BB30EBE9BA7A3C64CA0F275EB8A8AEAF4D8D8D90745ECA030A53A3),
    (0x0A6D5A3B2CE1AD45C50C781237E8FFB15561CAB2C951AF13A715EAC281F8BC26,
     0x1EFEB0F79C028A5B40619DC70D5A7B4C7F042288D865DFD20C0EDDD08F4640C5),
    (0x687D90F45E16B9989509D9376105A26E38DCCBE9BCA7B568B3FF080F3E7FAE36,
     0x7125C5C0742C3F36CEAA8D1E96A92336BDBC7B67E910D1E8894666BFE4EC768F),
    (0xA6B51EF0635476BA0DD64A070DBAE1B03D40FFA04540DB807A8C25A016934B59,
     0x34FC0622C03F0D265D9586ABC5DDEE790CE9F55CAD3EBE078B9C5DBCD29C76C7),
    (0x5864A15AC500138A92E6F7B757700CE2ACB33DC63A39381356789C5B5E80E934,
     0xD9D7D3FC91CF5B94DE6B3164818BDA7B1F94B769A0140A0818EDF314A27A22C5),
    (0x76EEC11365EFC3D126A77BA8E75286C6C874A7A535178A719AC578AC2D7C0DA1,
     0x2851E7756D133177D967F0EB312F9010ADA431A4A36472924F104597CF38F81A),
    (0x5568B9B2ABF287B878549106D6C5FD39697C945D036B012C7B11A360CEC2D12B,
     0xEE2CCF0A4D1EDD6CE35F5B46A6B94A43235D7099346510C336B2E59908358A6E),
    (0x82CAF7A546F8AA08D6C4E9A2A000CD53C3C8B1DA3C7F855CA4E8D3FBC1E162A3,
     0xA65916B4821898C57B9A14C94A9744A18CB42534D7EC6E1D716F82181CED7874),
    (0xCA6AF44DD13F54E31F3B49ABBB4AB59AB1BA111F8D406AA52D1AA68D8BB6FC24,
     0x69183BA2F68CF15D76BDDF466E52D437EA63BB2D229D0EF62A9BC0EE85225ADC),
    (0x68339AA474E817507BBF3E99195FE0B99B4B92FA2F6C4AC5126D49D07714105E,
     0xB4577719708735E654DFC397551052B30C410DB2B4695C0C4E4293FECD7C7B6A),
    (0x05A3D07C5CB14F5CBE76DCCEEA16A7FC1640E2E8B369DAF9D1B9C8985716E288,
     0x469D4E680CC51765007A43940615712B89A91E77EC4E281AE10C3BA711AD85D3),
    (0xFED1F65A43A7E5EFC3CDC402D1AFC6F5D691EBE19EEA39D9A9828ECC46CEC736,
     0x56B90EE82869B2AF1F90B9DC2699C429AD58B27D2E6C189014784335FF742D5F),
    (0x77ED36AF15D4022005DB6C1CDA1DA032321BB494112606ABA5166C620C4B37E2,
     0x2CCDA12D97BF3D15125959B69233690118B19077C1EFF515E83CDD8FFD5D41E7),
    (0x7DBC4F2310321EFDDDE3689E3279B301632CC3F9AB3F8BD2985F2D6F10CED1BF,
     0xEC1297914813B75635D9857B2A5DB5B7311B89A3B041DE2476AAC80C7E011708),
    (0x7C47BBE84801FDA0C3FBC15A6AE784CF0D50D1FD70FDFA2EE6BE14C195DC0D4C,
     0x5F5FCB635E147FFAB4236DA91ED57EABD5D707819C3155F4FB67DE5BA522CFFC),
    (0x7D15F70D76D83D74C13CA0CF80361B33BC6C410C51DF17A52925E4D53D7C6E5F,
     0xADE2DFA925D05383B4A7E1BCB177B8B1DAF06041D7A77EF692B44CB909DF7C71),
    (0x610E03661C569BE20771A0E34EB88077615EB5291E370D4B136AE96501FE0933,
     0x525BF643591D97ED4FBE8D459A27B970279A25C2B8ADD99C8BA7FCF50CE9D16C),
    (0xDA624E3BDEA4665723A78F663E04278E09FB30CE6E1B24CE1E8B20757CA40A70,
     0xB2A3F1C3F1D4A19D4E8416E3A5D4078F815809AA52C9B4A2BB5C9ED720C3351B),
    (0xCB5855304900A2D853224488E3618E2768776F67E5A8B9276CE9DE216BD10EE1,
     0x3743AA0F8677631A42ED570C52C928D09A26A9338E3636007421A2C3B4FB554C),
    (0x16873E904F2F39ED9B9DA917C3E59BFDCE5E64A593472BACFB61322B698E0976,
     0xBB67AE3AAC518B596E748B486BAFC3817ED846E34566667E487FBAA28F16AEAA),
    (0xC1D617F8D3A819CAF71CDE87BE65470212A67983617D2DF79EE3E9A5E10B1910,
     0x70235E71E41A211AB86F512E2E90A1016E9FFD42E1A5B4BB9197BE134E73B0CE),
    (0x2E0E66AD1E2519187907A17692A69931BA13CE823D9677AD3E815F3D7E9162A7,
     0xC0E4FC8868B903DE05C6CEF6E4EAEEC375A59ED2BFD03E2B119BBF1E45C6357A),
    (0x557E648D4B8B93F5224D5194BF9377E1643E6A6BE34811C0800115AD19956D36,
     0x6EDA103C2D917D00E3864F20D66A49FE10009999AD2BE4408337FDD95B35F069),
    (0x9A63104744C59FB967C7A66C37D4338A952FD217A420C580934BE6B0EDA5D4AD,
     0x06FB28FF4E7242136F27B1A738A8D29F08912D96B42CCF599D33251D0E674E59),
    (0x04DF823CA1693D0E3CB62B950AC39EE2D8572AD92DACC1E71F7F3E15470E4974,
     0x7621EB4B227C50E42BE3C2FC76C3854E65180AA91CD24B132E6DBA5692F688BE),
    (0xA7163A195B204979D7E94CECB2877DD72B765F1D4DA1629CBB04948301EE2C95,
     0x6AA74F854E5BE85F07FD4139E73AF6420B63EBCA105592FE5BCD3C31800232CC),
    (0xB57B0CD4F8E0F56C6C4C2850C5F9ADBD07552FEC1CB424061A942AEE0A011BBA,
     0x5E9CB87349E4379F3D3BC75B80EC06E34B977A9048F17D27DF26C30C7D548746),
    (0x9659F8EC8F68E1DFA278149BF0A2C89E40E7E9E572D3A2C8EF2159A8FA71D352,
     0xA0BCA989886D5A05549E5DC59E4D58C4E274CE708D4D4643CD712ACEC0454749),
    (0x532C2400F2DA0D25CA9D4E11D395A0AF62F267AB613BC26115B2DFF985D3C406,
     0xD13F77A1371066767DA15B2596FD4875D625A946342F8AF16073B19A0469421E),
    (0x77AC7C472615531440061FA8333170B68DA950DFEA14942DBFCB295A83292128,
     0x9A9540FB15CBEADFC056C90F1A3125266B58742A9431BCE5430210C139F1933E),
    (0x1D941511C8C717D143C91503BCED453438285826CCB1448FF81BB09FEFE498CD,
     0xB43B475765DBFB2AAF25E1CCCF94576A5D91BDF1E4B429409D756774F5E61DA1),
    (0xC8E1A92027032ADF2B2A164CC5962118C15F9AA649247C476543E025CFB3255B,
     0xDEECA780CC029B06FA23395E3A32D0FAAAA9B408C7059F87DEC0D01454A9B034),
    (0xDC3E18B4545BF4051F1C31B2AC4056A54ACDA360CE606C9D02D13A878433E929,
     0x53C55A93B13FE63F292DA8FBEB8CBF2892FE12344CE56AF064A30AE39E49D0B3),
    (0xFCFCF48A0442946C396C00448FC9F2118B6B869539A8973AD0330EAF2C8E018F,
     0xD9BC4FE8F5E69313CE337060B53A2337504380B3FFA6CC72895091F323AC9A15),
    (0x8546AC0474973AD5BB7F61D8996A1A7673C0242BCF8457C3F23D3A396010ACED,
     0x189F273A6F472D8CE8CF13252276ACE0D69D45ED702250F297AE6732DDF94339)
  ]

private def checkDblStart : Bool :=
  match dblChain with
  | [] => false
  | (ax, ay) :: _ =>
      let J := jacSMul 256 dblStart (Gx, Gy, 1)
      decide (ax < p) && decide (ay < p) &&
      decide (J.2.2 % p ≠ 0) &&
      decide (J.1 % p = (ax * J.2.2 ^ 2) % p) &&
      decide (J.2.1 % p = (ay * J.2.2 ^ 3) % p)

private def checkAffineDbl (P₁ P₂ : ℕ × ℕ) : Bool :=
  let (x₁, y₁) := P₁
  let (x₂, y₂) := P₂
  let s := (3 * ((x₁ * x₁) % p)) % p
  let d := (2 * y₁) % p
  decide (x₂ < p) && decide (y₂ < p) && decide (y₁ ≠ 0) &&
  decide ((s * s) % p = (((d * d) % p) * ((x₂ + 2 * x₁) % p)) % p) &&
  decide ((d * ((y₂ + y₁) % p)) % p = (s * msub x₁ x₂) % p)

private def checkDblChain : ℕ → List (ℕ × ℕ) → Bool
  | _, [] => true
  | k, [(x₁, y₁)] =>
      decide (2 ^ 256 - n ≤ k) && decide (k < n) && decide (x₁ < p) && decide (y₁ < p)
  | k, (x₁, y₁) :: (x₂, y₂) :: rest =>
      decide (2 ^ 256 - n ≤ k) && decide (k < n) &&
      checkAffineDbl (x₁, y₁) (x₂, y₂) &&
      checkDblChain ((2 * k) % n) ((x₂, y₂) :: rest)

private theorem dblStart_valid : checkDblStart = true := by decide
private theorem dblChain_valid : checkDblChain dblStart dblChain = true := by decide

private def dblChainWithK : ℕ → List (ℕ × ℕ) → List (ℕ × ℕ × ℕ)
  | _, [] => []
  | k, (ax, ay) :: rest => (k, ax, ay) :: dblChainWithK ((2 * k) % n) rest

private theorem msub_cast_push (a b : ℕ) :
    ((msub a b : ℕ) : ZMod p) = (a : ZMod p) - (b : ZMod p) := by
  unfold msub
  have hbp : b % p ≤ p := le_of_lt (Nat.mod_lt b p_prime.pos)
  have hle : b % p ≤ a % p + p := le_trans hbp (Nat.le_add_left p (a % p))
  rw [ZMod.natCast_mod, Nat.cast_sub hle, Nat.cast_add, ZMod.natCast_mod, ZMod.natCast_mod,
    ZMod.natCast_self, add_zero]

private theorem zmod_eq_of_mod_eq_push {a b : ℕ} (h : a % p = b % p) :
    (a : ZMod p) = (b : ZMod p) := by
  rw [← ZMod.natCast_mod a p, ← ZMod.natCast_mod b p, h]

private theorem two_ne_zero_zmod_p_push : (2 : ZMod p) ≠ 0 := by
  intro h0
  have hdvd : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp h0
  have hle : p ≤ 2 := Nat.le_of_dvd (by decide) hdvd
  have hgt : 2 < p := by decide
  omega

private theorem affineDbl_spec {P₁ P₂ : ℕ × ℕ}
    (hy₁ : P₁.2 < p) (hns₁ : affCurve.Nonsingular (P₁.1 : ZMod p) (P₁.2 : ZMod p))
    (hstep : checkAffineDbl P₁ P₂ = true) :
    P₂.1 < p ∧ P₂.2 < p ∧
    ∃ hns₂ : affCurve.Nonsingular (P₂.1 : ZMod p) (P₂.2 : ZMod p),
      (WeierstrassCurve.Affine.Point.some (P₁.1 : ZMod p) (P₁.2 : ZMod p) hns₁) +
        (WeierstrassCurve.Affine.Point.some (P₁.1 : ZMod p) (P₁.2 : ZMod p) hns₁) =
        WeierstrassCurve.Affine.Point.some (P₂.1 : ZMod p) (P₂.2 : ZMod p) hns₂ := by
  rcases P₁ with ⟨x₁, y₁⟩
  rcases P₂ with ⟨x₂, y₂⟩
  dsimp only at hy₁ hns₁ ⊢
  unfold checkAffineDbl at hstep
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hstep
  rcases hstep with ⟨⟨⟨⟨hx₂, hy₂⟩, hy₁_ne0⟩, hX_mod⟩, hY_mod⟩
  refine ⟨hx₂, hy₂, ?_⟩
  have hy₁_z_ne : (y₁ : ZMod p) ≠ 0 := by
    intro h0
    have hval := congrArg ZMod.val h0
    rw [ZMod.val_natCast_of_lt hy₁, ZMod.val_zero] at hval
    exact hy₁_ne0 hval
  have h2y₁_ne : (2 : ZMod p) * (y₁ : ZMod p) ≠ 0 :=
    mul_ne_zero two_ne_zero_zmod_p_push hy₁_z_ne
  have hnegY : affCurve.negY (x₁ : ZMod p) (y₁ : ZMod p) = -(y₁ : ZMod p) := by
    rw [WeierstrassCurve.Affine.negY]
    have ha1 : affCurve.a₁ = 0 := rfl
    have ha3 : affCurve.a₃ = 0 := rfl
    rw [ha1, ha3]; ring
  have hyneg : (y₁ : ZMod p) ≠ affCurve.negY (x₁ : ZMod p) (y₁ : ZMod p) := by
    rw [hnegY]
    intro heq
    apply h2y₁_ne
    linear_combination heq
  have hadd := WeierstrassCurve.Affine.Point.add_of_Y_ne hyneg (h₁ := hns₁) (h₂ := hns₁)
  have hsl : affCurve.slope (x₁ : ZMod p) (x₁ : ZMod p) (y₁ : ZMod p) (y₁ : ZMod p) =
      3 * (x₁ : ZMod p) ^ 2 / (2 * (y₁ : ZMod p)) := by
    rw [WeierstrassCurve.Affine.slope_of_Y_ne rfl hyneg, hnegY]
    have ha1 : affCurve.a₁ = 0 := rfl
    have ha2 : affCurve.a₂ = 0 := rfl
    have ha4 : affCurve.a₄ = 0 := rfl
    rw [ha1, ha2, ha4]
    congr 1 <;> ring
  have hX_z : (3 * ((x₁ : ZMod p) * (x₁ : ZMod p))) * (3 * ((x₁ : ZMod p) * (x₁ : ZMod p))) =
      ((2 * (y₁ : ZMod p)) * (2 * (y₁ : ZMod p))) *
        ((x₂ : ZMod p) + 2 * (x₁ : ZMod p)) := by
    have hz := zmod_eq_of_mod_eq_push hX_mod
    simpa only [Nat.cast_mul, ZMod.natCast_mod, Nat.cast_add, Nat.cast_ofNat] using hz
  have hY_z : (2 * (y₁ : ZMod p)) * ((y₂ : ZMod p) + (y₁ : ZMod p)) =
      (3 * ((x₁ : ZMod p) * (x₁ : ZMod p))) * ((x₁ : ZMod p) - (x₂ : ZMod p)) := by
    have hz := zmod_eq_of_mod_eq_push hY_mod
    simpa only [Nat.cast_mul, ZMod.natCast_mod, Nat.cast_add, Nat.cast_ofNat, msub_cast_push] using hz
  have haddX_eq : affCurve.addX (x₁ : ZMod p) (x₁ : ZMod p)
      (affCurve.slope (x₁ : ZMod p) (x₁ : ZMod p) (y₁ : ZMod p) (y₁ : ZMod p)) = (x₂ : ZMod p) := by
    rw [WeierstrassCurve.Affine.addX, hsl]
    have ha1 : affCurve.a₁ = 0 := rfl
    have ha2 : affCurve.a₂ = 0 := rfl
    rw [ha1, ha2]
    field_simp [two_ne_zero_zmod_p_push, hy₁_z_ne]
    linear_combination hX_z
  have haddY_eq : affCurve.addY (x₁ : ZMod p) (x₁ : ZMod p) (y₁ : ZMod p)
      (affCurve.slope (x₁ : ZMod p) (x₁ : ZMod p) (y₁ : ZMod p) (y₁ : ZMod p)) = (y₂ : ZMod p) := by
    rw [WeierstrassCurve.Affine.addY, WeierstrassCurve.Affine.negAddY,
      WeierstrassCurve.Affine.negY, haddX_eq, hsl]
    have ha1 : affCurve.a₁ = 0 := rfl
    have ha3 : affCurve.a₃ = 0 := rfl
    rw [ha1, ha3]
    field_simp [two_ne_zero_zmod_p_push, hy₁_z_ne]
    linear_combination -hY_z
  rcases hpt : (WeierstrassCurve.Affine.Point.some (x₁ : ZMod p) (y₁ : ZMod p) hns₁) +
      (WeierstrassCurve.Affine.Point.some (x₁ : ZMod p) (y₁ : ZMod p) hns₁) with
    _ | ⟨rx, ry, hns_r⟩
  · rw [hpt] at hadd; cases hadd
  · rw [hpt] at hadd
    cases hadd
    have hns' : affCurve.Nonsingular (x₂ : ZMod p) (y₂ : ZMod p) := by
      rw [← haddX_eq, ← haddY_eq]
      exact hns_r
    refine ⟨hns', ?_⟩
    have hsome_eq : ∀ {a₁ b₁ a₂ b₂ : ZMod p}
        {h₁ : affCurve.Nonsingular a₁ b₁} {h₂ : affCurve.Nonsingular a₂ b₂},
        a₁ = a₂ → b₁ = b₂ →
        WeierstrassCurve.Affine.Point.some a₁ b₁ h₁ = WeierstrassCurve.Affine.Point.some a₂ b₂ h₂ := by
      rintro _ _ _ _ _ _ rfl rfl; rfl
    exact hsome_eq haddX_eq haddY_eq

private theorem dblChainWithK_represents_aux :
    ∀ (l : List (ℕ × ℕ)) (k : ℕ),
      checkDblChain k l = true →
      (match l with
       | [] => True
       | (x₁, y₁) :: _ =>
           x₁ < p ∧ y₁ < p ∧
           ∃ hns : affCurve.Nonsingular (x₁ : ZMod p) (y₁ : ZMod p),
             ((k : ZMod n) • gen).1 =
               WeierstrassCurve.Affine.Point.some (x₁ : ZMod p) (y₁ : ZMod p) hns) →
      ∀ entry ∈ dblChainWithK k l,
        2 ^ 256 - n ≤ entry.1 ∧ entry.1 < n ∧
        entry.2.1 < p ∧ entry.2.2 < p ∧
        ∃ hns : affCurve.Nonsingular (entry.2.1 : ZMod p) (entry.2.2 : ZMod p),
          ((entry.1 : ZMod n) • gen).1 =
            WeierstrassCurve.Affine.Point.some (entry.2.1 : ZMod p) (entry.2.2 : ZMod p) hns
  | [], _, _, _, _, hmem => by simp [dblChainWithK] at hmem
  | [(x₁, y₁)], k, hchk, hhead, entry, hmem => by
      simp only [dblChainWithK, List.mem_singleton] at hmem
      subst hmem
      simp only [checkDblChain, Bool.and_eq_true, decide_eq_true_eq] at hchk
      rcases hchk with ⟨⟨⟨hlo, hhi⟩, _⟩, _⟩
      exact ⟨hlo, hhi, hhead⟩
  | (x₁, y₁) :: (x₂, y₂) :: rest, k, hchk, hhead, entry, hmem => by
      rw [dblChainWithK, List.mem_cons] at hmem
      simp only [checkDblChain, Bool.and_eq_true, decide_eq_true_eq] at hchk
      rcases hchk with ⟨⟨⟨hlo, hhi⟩, hstep⟩, hrest⟩
      rcases hmem with rfl | hmem_rest
      · exact ⟨hlo, hhi, hhead⟩
      · rcases hhead with ⟨_, hy₁, hns₁, hpt₁⟩
        obtain ⟨hx₂, hy₂, hns₂, hdbl⟩ := affineDbl_spec hy₁ hns₁ hstep
        have hpt₂ : ((((2 * k) % n : ℕ) : ZMod n) • gen).1 =
            WeierstrassCurve.Affine.Point.some (x₂ : ZMod p) (y₂ : ZMod p) hns₂ := by
          have hk_eq : (((2 * k) % n : ℕ) : ZMod n) = (k : ZMod n) + (k : ZMod n) := by
            rw [ZMod.natCast_mod, two_mul, Nat.cast_add]
          rw [hk_eq, add_smul]
          change ((k : ZMod n) • gen).1 + ((k : ZMod n) • gen).1 = _
          rw [hpt₁, hdbl]
        exact dblChainWithK_represents_aux ((x₂, y₂) :: rest) ((2 * k) % n) hrest
          ⟨hx₂, hy₂, hns₂, hpt₂⟩ entry hmem_rest

private theorem dblChainWithK_represents :
    ∀ entry ∈ dblChainWithK dblStart dblChain,
      2 ^ 256 - n ≤ entry.1 ∧ entry.1 < n ∧
      entry.2.1 < p ∧ entry.2.2 < p ∧
      ∃ hns : affCurve.Nonsingular (entry.2.1 : ZMod p) (entry.2.2 : ZMod p),
        ((entry.1 : ZMod n) • gen).1 =
          WeierstrassCurve.Affine.Point.some (entry.2.1 : ZMod p) (entry.2.2 : ZMod p) hns := by
  apply dblChainWithK_represents_aux dblChain dblStart dblChain_valid
  cases hch : dblChain with
  | nil => trivial
  | cons hd tl =>
      rcases hd with ⟨ax, ay⟩
      have hchk := dblStart_valid
      unfold checkDblStart at hchk
      rw [hch] at hchk
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hchk
      rcases hchk with ⟨⟨⟨⟨haxp, hayp⟩, hZne_m⟩, hX_m⟩, hY_m⟩
      refine ⟨haxp, hayp, ?_⟩
      have hhi : dblStart < n := by decide
      have hrep := jacRep_smul_G 256 dblStart (lt_trans hhi n_bit_bounds.2)
      set J := jacSMul 256 dblStart (Gx, Gy, 1)
      have hZne : (J.2.2 : ZMod p) ≠ 0 := by
        intro h0
        exact hZne_m (Nat.mod_eq_zero_of_dvd ((ZMod.natCast_eq_zero_iff _ p).mp h0))
      rcases hrep with ⟨hZ0, _⟩ | ⟨px, py, hns, _, hpt, hX, hY⟩
      · exact absurd hZ0 hZne
      · have hXc : (J.1 : ZMod p) = (ax : ZMod p) * (J.2.2 : ZMod p) ^ 2 := by
          simpa only [Nat.cast_mul, Nat.cast_pow] using zmod_eq_of_mod_eq_push hX_m
        have hYc : (J.2.1 : ZMod p) = (ay : ZMod p) * (J.2.2 : ZMod p) ^ 3 := by
          simpa only [Nat.cast_mul, Nat.cast_pow] using zmod_eq_of_mod_eq_push hY_m
        have hpx : px = (ax : ZMod p) :=
          mul_right_cancel₀ (pow_ne_zero 2 hZne) (hX.symm.trans hXc)
        have hpy : py = (ay : ZMod p) :=
          mul_right_cancel₀ (pow_ne_zero 3 hZne) (hY.symm.trans hYc)
        subst hpx; subst hpy
        refine ⟨hns, ?_⟩
        rw [zmod_smul_gen_val, ZMod.val_natCast_of_lt hhi, hpt]

/-! ### 2b. `131,072`-Bit Outer-Product Bitmask Engine & Kernel Coverage Proofs -/

private def packCoord512 (ax ay : ℕ) : ℕ :=
  ax ||| (ay <<< 256)

private def fullMask256 : ℕ := (1 <<< 256) - 1
private def fullMask512 : ℕ := (1 <<< 512) - 1
private def allOnes131072 : ℕ := (1 <<< 131072) - 1

private theorem testBit_eq_false_of_lt_two_pow {a k i : ℕ} (ha : a < 2 ^ k) (hki : k ≤ i) :
    a.testBit i = false := by
  rw [Nat.testBit_eq_decide_div_mod_eq]
  have hlt : a < 2 ^ i := lt_of_lt_of_le ha (Nat.pow_le_pow_right (by decide) hki)
  rw [Nat.div_eq_of_lt hlt]
  rfl

private theorem packCoord512_lt {ax ay : ℕ} (hax : ax < 2 ^ 256) (hay : ay < 2 ^ 256) :
    packCoord512 ax ay < 2 ^ 512 := by
  unfold packCoord512
  apply Nat.or_lt_two_pow
  · exact lt_trans hax (Nat.pow_lt_pow_right (by decide) (by decide : 256 < 512))
  · rw [Nat.shiftLeft_eq]
    have hpow : 2 ^ 256 * 2 ^ 256 = 2 ^ 512 := by rw [← pow_add]
    rw [← hpow]
    exact Nat.mul_lt_mul_of_pos_right hay (Nat.pow_pos (by decide : 0 < 2))

private theorem testBit_packCoord512 {ax ay c : ℕ} (hax : ax < 2 ^ 256) :
    (packCoord512 ax ay).testBit c =
      (if c < 256 then ax.testBit c else ay.testBit (c - 256)) := by
  unfold packCoord512
  rw [Nat.testBit_or, Nat.testBit_shiftLeft]
  by_cases hc : c < 256
  · have hge : ¬(256 ≤ c) := by omega
    simp [hc, hge]
  · have hge : 256 ≤ c := by omega
    have hax0 : ax.testBit c = false := testBit_eq_false_of_lt_two_pow hax hge
    simp [hc, hge, hax0]

private theorem testBit_shiftLeft_one_sub_one {m i : ℕ} (hi : i < m) :
    ((1 <<< m) - 1).testBit i = true := by
  rw [Nat.shiftLeft_eq, one_mul, Nat.testBit_two_pow_sub_one]
  exact decide_eq_true hi

private theorem testBit_fullMask256 {j : ℕ} (hj : j < 256) :
    fullMask256.testBit j = true :=
  testBit_shiftLeft_one_sub_one hj

private theorem testBit_fullMask512 {c : ℕ} (hc : c < 512) :
    fullMask512.testBit c = true :=
  testBit_shiftLeft_one_sub_one hc

private theorem testBit_allOnes131072 {i : ℕ} (hi : i < 131072) :
    allOnes131072.testBit i = true :=
  testBit_shiftLeft_one_sub_one hi

private theorem xor_fullMask512_lt {x : ℕ} (hx : x < 2 ^ 512) :
    (fullMask512 ^^^ x) < 2 ^ 512 := by
  apply Nat.xor_lt_two_pow
  · have heq : fullMask512 = 2 ^ 512 - 1 := by simp [fullMask512, Nat.shiftLeft_eq]
    rw [heq]; exact Nat.sub_lt (Nat.pow_pos (by decide : 0 < 2)) (by decide)
  · exact hx

/-- Divide-and-conquer `2^d × 512`-bit outer product: bit `512 * j + b` is `k.testBit j && z.testBit b`. -/
private def outerProdPow : ℕ → ℕ → ℕ → ℕ
  | 0, k, z => if k % 2 = 1 then z else 0
  | d + 1, k, z =>
      let s := 1 <<< d
      outerProdPow d k z ||| (outerProdPow d (k >>> s) z <<< (512 * s))

private theorem outerProdPow_lt :
    ∀ (d k z : ℕ), z < 2 ^ 512 → outerProdPow d k z < 2 ^ (512 * 2 ^ d)
  | 0, k, z, hz => by
      simp only [outerProdPow, pow_zero, mul_one]
      split_ifs
      · exact hz
      · exact Nat.pow_pos (by decide : 0 < 2)
  | d + 1, k, z, hz => by
      simp only [outerProdPow]
      have hs : 1 <<< d = 2 ^ d := by simp [Nat.shiftLeft_eq]
      rw [hs]
      have hlo : outerProdPow d k z < 2 ^ (512 * 2 ^ d) := outerProdPow_lt d k z hz
      have hhi : outerProdPow d (k >>> 2 ^ d) z < 2 ^ (512 * 2 ^ d) :=
        outerProdPow_lt d (k >>> 2 ^ d) z hz
      have hexp : 512 * 2 ^ (d + 1) = 512 * 2 ^ d + 512 * 2 ^ d := by
        rw [pow_succ]; ring
      apply Nat.or_lt_two_pow
      · exact lt_of_lt_of_le hlo (Nat.pow_le_pow_right (by decide) (by omega))
      · rw [Nat.shiftLeft_eq, hexp, pow_add]
        exact Nat.mul_lt_mul_of_pos_right hhi (Nat.pow_pos (by decide : 0 < 2))

private theorem testBit_outerProdPow :
    ∀ (d k z j b : ℕ), z < 2 ^ 512 → j < 2 ^ d → b < 512 →
      (outerProdPow d k z).testBit (512 * j + b) = (k.testBit j && z.testBit b)
  | 0, k, z, j, b, _, hj, _ => by
      have hj0 : j = 0 := by simp at hj; omega
      subst hj0
      simp only [outerProdPow, mul_zero, zero_add]
      have hk0 : k.testBit 0 = decide (k % 2 = 1) := by
        rw [Nat.testBit_zero]
      rw [hk0]
      split_ifs with h
      · simp [h]
      · simp [h]
  | d + 1, k, z, j, b, hz, hj, hb => by
      simp only [outerProdPow]
      have hs : 1 <<< d = 2 ^ d := by simp [Nat.shiftLeft_eq]
      rw [hs, Nat.testBit_or, Nat.testBit_shiftLeft]
      by_cases hjd : j < 2 ^ d
      · have hlt : ¬(512 * 2 ^ d ≤ 512 * j + b) := by omega
        simp only [ge_iff_le, hlt, decide_false, Bool.false_and, Bool.or_false]
        exact testBit_outerProdPow d k z j b hz hjd hb
      · have hge : 512 * 2 ^ d ≤ 512 * j + b := by omega
        have hlo0 : (outerProdPow d k z).testBit (512 * j + b) = false :=
          testBit_eq_false_of_lt_two_pow (outerProdPow_lt d k z hz) hge
        have hsub : 512 * j + b - 512 * 2 ^ d = 512 * (j - 2 ^ d) + b := by
          have : 2 ^ d ≤ j := by omega
          omega
        have hj' : j - 2 ^ d < 2 ^ d := by rw [pow_succ] at hj; omega
        simp only [hlo0, ge_iff_le, hge, decide_true, Bool.true_and, Bool.false_or, hsub]
        rw [testBit_outerProdPow d (k >>> 2 ^ d) z (j - 2 ^ d) b hz hj' hb, Nat.testBit_shiftRight]
        have hadd : 2 ^ d + (j - 2 ^ d) = j := by omega
        rw [hadd]

private def entriesFF : List (ℕ × ℕ) :=
  (dblChainWithK dblStart dblChain).map fun (k, ax, ay) =>
    let zv := fullMask512 ^^^ packCoord512 ax ay
    (zv, outerProdPow 8 k zv)

private def entriesTT : List (ℕ × ℕ) :=
  (dblChainWithK dblStart dblChain).map fun (k, ax, ay) =>
    let pv := packCoord512 ax ay
    (pv, outerProdPow 8 (fullMask256 ^^^ k) pv)

private def entriesSingleTF : List ℕ :=
  (dblChainWithK dblStart dblChain).map fun (k, ax, ay) =>
    outerProdPow 8 k (packCoord512 ax ay)

private def entriesSingleFT : List ℕ :=
  (dblChainWithK dblStart dblChain).map fun (k, ax, ay) =>
    outerProdPow 8 (fullMask256 ^^^ k) (fullMask512 ^^^ packCoord512 ax ay)

private def pairCoverFast (a target : ℕ) : List (ℕ × ℕ) → ℕ → ℕ
  | [], acc => acc
  | (mask, prod) :: rest, acc =>
      if acc == target then acc
      else if mask.testBit a then pairCoverFast a target rest (acc ||| prod)
      else pairCoverFast a target rest acc

private def singleCoverFast (target : ℕ) : List ℕ → ℕ → ℕ
  | [], acc => acc
  | prod :: rest, acc =>
      if acc == target then acc
      else singleCoverFast target rest (acc ||| prod)

private theorem singleTF_ok :
    decide (singleCoverFast allOnes131072 entriesSingleTF 0 = allOnes131072) = true := by
  decide

private theorem singleFT_ok :
    decide (singleCoverFast allOnes131072 entriesSingleFT 0 = allOnes131072) = true := by
  decide

private theorem pairFF_ok :
    (List.range 512).all (fun a =>
      decide (pairCoverFast a allOnes131072 entriesFF 0 = allOnes131072)) = true := by
  decide

private theorem pairTT_ok :
    (List.range 512).all (fun a =>
      decide (pairCoverFast a allOnes131072 entriesTT 0 = allOnes131072)) = true := by
  decide

private theorem pairFF_ok_all {a : ℕ} (ha : a < 512) :
    pairCoverFast a allOnes131072 entriesFF 0 = allOnes131072 :=
  decide_eq_true_eq.mp (List.all_eq_true.mp pairFF_ok a (List.mem_range.mpr ha))

private theorem pairTT_ok_all {a : ℕ} (ha : a < 512) :
    pairCoverFast a allOnes131072 entriesTT 0 = allOnes131072 :=
  decide_eq_true_eq.mp (List.all_eq_true.mp pairTT_ok a (List.mem_range.mpr ha))

private theorem pairCoverFast_false (a target i : ℕ) (ms : List (ℕ × ℕ)) (init : ℕ)
    (hinit : init.testBit i = false)
    (hno : ∀ p ∈ ms, ¬(p.1.testBit a = true ∧ p.2.testBit i = true)) :
    (pairCoverFast a target ms init).testBit i = false := by
  induction ms generalizing init with
  | nil => exact hinit
  | cons hd tl ih =>
      unfold pairCoverFast
      by_cases heq : (init == target) = true
      · simp only [heq, ↓reduceIte]
        exact hinit
      · simp only [heq]
        by_cases ha : hd.1.testBit a = true
        · simp only [ha, ↓reduceIte]
          apply ih
          · rw [Nat.testBit_or, hinit, Bool.false_or]
            cases hb : hd.2.testBit i
            · rfl
            · exact absurd ⟨ha, hb⟩ (hno hd (by simp))
          · intro p hp; exact hno p (by simp [hp])
        · simp only [ha]
          exact ih init hinit (fun p hp => hno p (by simp [hp]))

private theorem singleCoverFast_false (target i : ℕ) (ms : List ℕ) (init : ℕ)
    (hinit : init.testBit i = false)
    (hno : ∀ m ∈ ms, m.testBit i ≠ true) :
    (singleCoverFast target ms init).testBit i = false := by
  induction ms generalizing init with
  | nil => exact hinit
  | cons hd tl ih =>
      unfold singleCoverFast
      by_cases heq : (init == target) = true
      · simp only [heq, ↓reduceIte]
        exact hinit
      · simp only [heq]
        apply ih
        · rw [Nat.testBit_or, hinit, Bool.false_or]
          cases hb : hd.testBit i
          · rfl
          · exact absurd hb (hno hd (by simp))
        · intro m hm; exact hno m (by simp [hm])

private theorem dblEntry_encode_and_eval {C : BoolCircuit 513 256} (hC : SolvesSecpExact C)
    {k ax ay : ℕ} (hmem : (k, ax, ay) ∈ dblChainWithK dblStart dblChain) :
    ax < 2 ^ 256 ∧ ay < 2 ^ 256 ∧
    encodeSecpPoint ((k : ZMod n) • gen) ⟨0, by decide⟩ = true ∧
    (∀ j : Fin 256, evalBool C (encodeSecpPoint ((k : ZMod n) • gen)) j = k.testBit j.val) ∧
    (∀ (a : Fin 513), 1 ≤ a.val →
      encodeSecpPoint ((k : ZMod n) • gen) a = (packCoord512 ax ay).testBit (a.val - 1)) := by
  obtain ⟨hlo, hhi, haxp, hayp, hns, hpt⟩ := dblChainWithK_represents (k, ax, ay) hmem
  have hax256 : ax < 2 ^ 256 := lt_trans haxp p_bit_bounds.2
  have hay256 : ay < 2 ^ 256 := lt_trans hayp p_bit_bounds.2
  refine ⟨hax256, hay256, ?_, ?_, ?_⟩
  · unfold encodeSecpPoint encodeAffinePoint
    rw [hpt]; rfl
  · intro j
    have heval := congrFun (evalBool_eq_encodeNat_of_exact hC hlo hhi) j
    simpa [encodeNat] using heval
  · intro a ha
    rw [testBit_packCoord512 hax256]
    unfold encodeSecpPoint encodeAffinePoint
    rw [hpt]
    dsimp only
    rw [ZMod.val_natCast_of_lt haxp, ZMod.val_natCast_of_lt hayp]
    have ha0 : a.val ≠ 0 := by omega
    simp only [ha0, ↓reduceIte]
    by_cases hle : a.val ≤ 256
    · have hlt : a.val - 1 < 256 := by omega
      simp [hle, hlt]
    · have hlt : ¬(a.val - 1 < 256) := by omega
      simp [hle, hlt]

private theorem exists_exact_bit_true_pair_false {C : BoolCircuit 513 256} (hC : SolvesSecpExact C)
    (j : Fin 256) (a b : Fin 513) (ha : 1 ≤ a.val) (hb : 1 ≤ b.val) :
    ∃ x : ZMod n,
      encodeSecpPoint (x • gen) ⟨0, by decide⟩ = true ∧
      evalBool C (encodeSecpPoint (x • gen)) j = true ∧
      encodeSecpPoint (x • gen) a = false ∧
      encodeSecpPoint (x • gen) b = false := by
  have ha' : a.val - 1 < 512 := by have := a.isLt; omega
  have hb' : b.val - 1 < 512 := by have := b.isLt; omega
  have hi : 512 * j.val + (b.val - 1) < 131072 := by have := j.isLt; omega
  have hex : ∃ p ∈ entriesFF,
      p.1.testBit (a.val - 1) = true ∧ p.2.testBit (512 * j.val + (b.val - 1)) = true := by
    by_contra hnone
    push Not at hnone
    have hno : ∀ p ∈ entriesFF,
        ¬(p.1.testBit (a.val - 1) = true ∧ p.2.testBit (512 * j.val + (b.val - 1)) = true) :=
      fun p hp ⟨h1, h2⟩ => hnone p hp h1 h2
    have hfalse := pairCoverFast_false (a.val - 1) allOnes131072
      (512 * j.val + (b.val - 1)) entriesFF 0 (Nat.zero_testBit _) hno
    rw [pairFF_ok_all ha', testBit_allOnes131072 hi] at hfalse
    exact Bool.noConfusion hfalse
  rcases hex with ⟨_, hmem, haM, hjbM⟩
  unfold entriesFF at hmem
  rcases List.mem_map.mp hmem with ⟨⟨k, ax, ay⟩, hchain, rfl⟩
  dsimp only at haM hjbM
  obtain ⟨hax256, hay256, haff, hev, hbits⟩ := dblEntry_encode_and_eval hC hchain
  have hzv_lt : (fullMask512 ^^^ packCoord512 ax ay) < 2 ^ 512 :=
    xor_fullMask512_lt (packCoord512_lt hax256 hay256)
  rw [testBit_outerProdPow 8 k _ j.val (b.val - 1) hzv_lt j.isLt hb', Bool.and_eq_true] at hjbM
  rcases hjbM with ⟨hkj, hbM⟩
  refine ⟨(k : ZMod n), haff, by rw [hev j, hkj], ?_, ?_⟩
  · rw [hbits a ha]
    rw [Nat.testBit_xor, testBit_fullMask512 ha'] at haM
    cases hp : (packCoord512 ax ay).testBit (a.val - 1)
    · rfl
    · simp [hp] at haM
  · rw [hbits b hb]
    rw [Nat.testBit_xor, testBit_fullMask512 hb'] at hbM
    cases hp : (packCoord512 ax ay).testBit (b.val - 1)
    · rfl
    · simp [hp] at hbM

private theorem exists_exact_bit_false_pair_true {C : BoolCircuit 513 256} (hC : SolvesSecpExact C)
    (j : Fin 256) (a b : Fin 513) (ha : 1 ≤ a.val) (hb : 1 ≤ b.val) :
    ∃ x : ZMod n,
      encodeSecpPoint (x • gen) ⟨0, by decide⟩ = true ∧
      evalBool C (encodeSecpPoint (x • gen)) j = false ∧
      encodeSecpPoint (x • gen) a = true ∧
      encodeSecpPoint (x • gen) b = true := by
  have ha' : a.val - 1 < 512 := by have := a.isLt; omega
  have hb' : b.val - 1 < 512 := by have := b.isLt; omega
  have hi : 512 * j.val + (b.val - 1) < 131072 := by have := j.isLt; omega
  have hex : ∃ p ∈ entriesTT,
      p.1.testBit (a.val - 1) = true ∧ p.2.testBit (512 * j.val + (b.val - 1)) = true := by
    by_contra hnone
    push Not at hnone
    have hno : ∀ p ∈ entriesTT,
        ¬(p.1.testBit (a.val - 1) = true ∧ p.2.testBit (512 * j.val + (b.val - 1)) = true) :=
      fun p hp ⟨h1, h2⟩ => hnone p hp h1 h2
    have hfalse := pairCoverFast_false (a.val - 1) allOnes131072
      (512 * j.val + (b.val - 1)) entriesTT 0 (Nat.zero_testBit _) hno
    rw [pairTT_ok_all ha', testBit_allOnes131072 hi] at hfalse
    exact Bool.noConfusion hfalse
  rcases hex with ⟨_, hmem, haM, hjbM⟩
  unfold entriesTT at hmem
  rcases List.mem_map.mp hmem with ⟨⟨k, ax, ay⟩, hchain, rfl⟩
  dsimp only at haM hjbM
  obtain ⟨hax256, hay256, haff, hev, hbits⟩ := dblEntry_encode_and_eval hC hchain
  have hpv_lt : packCoord512 ax ay < 2 ^ 512 := packCoord512_lt hax256 hay256
  rw [testBit_outerProdPow 8 _ _ j.val (b.val - 1) hpv_lt j.isLt hb', Bool.and_eq_true] at hjbM
  rcases hjbM with ⟨hkj, hbM⟩
  rw [Nat.testBit_xor, testBit_fullMask256 j.isLt] at hkj
  have hkjF : k.testBit j.val = false := by
    cases hk : k.testBit j.val
    · rfl
    · simp [hk] at hkj
  refine ⟨(k : ZMod n), haff, by rw [hev j, hkjF], ?_, ?_⟩
  · rw [hbits a ha]; exact haM
  · rw [hbits b hb]; exact hbM

private theorem exists_exact_bit_true_single_true {C : BoolCircuit 513 256} (hC : SolvesSecpExact C)
    (j : Fin 256) (a : Fin 513) (ha : 1 ≤ a.val) :
    ∃ x : ZMod n,
      encodeSecpPoint (x • gen) ⟨0, by decide⟩ = true ∧
      evalBool C (encodeSecpPoint (x • gen)) j = true ∧
      encodeSecpPoint (x • gen) a = true := by
  have ha' : a.val - 1 < 512 := by have := a.isLt; omega
  have hi : 512 * j.val + (a.val - 1) < 131072 := by have := j.isLt; omega
  have hex : ∃ m ∈ entriesSingleTF, m.testBit (512 * j.val + (a.val - 1)) = true := by
    by_contra hnone; push Not at hnone
    have hfalse := singleCoverFast_false allOnes131072 (512 * j.val + (a.val - 1))
      entriesSingleTF 0 (Nat.zero_testBit _) hnone
    rw [decide_eq_true_eq.mp singleTF_ok, testBit_allOnes131072 hi] at hfalse
    exact Bool.noConfusion hfalse
  rcases hex with ⟨_, hmem, hjaM⟩
  unfold entriesSingleTF at hmem
  rcases List.mem_map.mp hmem with ⟨⟨k, ax, ay⟩, hchain, rfl⟩
  obtain ⟨hax256, hay256, haff, hev, hbits⟩ := dblEntry_encode_and_eval hC hchain
  have hpv_lt : packCoord512 ax ay < 2 ^ 512 := packCoord512_lt hax256 hay256
  rw [testBit_outerProdPow 8 k _ j.val (a.val - 1) hpv_lt j.isLt ha', Bool.and_eq_true] at hjaM
  exact ⟨(k : ZMod n), haff, by rw [hev j, hjaM.1], by rw [hbits a ha, hjaM.2]⟩

private theorem exists_exact_bit_false_single_false {C : BoolCircuit 513 256} (hC : SolvesSecpExact C)
    (j : Fin 256) (a : Fin 513) (ha : 1 ≤ a.val) :
    ∃ x : ZMod n,
      encodeSecpPoint (x • gen) ⟨0, by decide⟩ = true ∧
      evalBool C (encodeSecpPoint (x • gen)) j = false ∧
      encodeSecpPoint (x • gen) a = false := by
  have ha' : a.val - 1 < 512 := by have := a.isLt; omega
  have hi : 512 * j.val + (a.val - 1) < 131072 := by have := j.isLt; omega
  have hex : ∃ m ∈ entriesSingleFT, m.testBit (512 * j.val + (a.val - 1)) = true := by
    by_contra hnone; push Not at hnone
    have hfalse := singleCoverFast_false allOnes131072 (512 * j.val + (a.val - 1))
      entriesSingleFT 0 (Nat.zero_testBit _) hnone
    rw [decide_eq_true_eq.mp singleFT_ok, testBit_allOnes131072 hi] at hfalse
    exact Bool.noConfusion hfalse
  rcases hex with ⟨_, hmem, hjaM⟩
  unfold entriesSingleFT at hmem
  rcases List.mem_map.mp hmem with ⟨⟨k, ax, ay⟩, hchain, rfl⟩
  obtain ⟨hax256, hay256, haff, hev, hbits⟩ := dblEntry_encode_and_eval hC hchain
  have hzv_lt : (fullMask512 ^^^ packCoord512 ax ay) < 2 ^ 512 :=
    xor_fullMask512_lt (packCoord512_lt hax256 hay256)
  rw [testBit_outerProdPow 8 _ _ j.val (a.val - 1) hzv_lt j.isLt ha', Bool.and_eq_true] at hjaM
  rcases hjaM with ⟨hkj, haM⟩
  rw [Nat.testBit_xor, testBit_fullMask256 j.isLt] at hkj
  have hkjF : k.testBit j.val = false := by
    cases hk : k.testBit j.val
    · rfl
    · simp [hk] at hkj
  refine ⟨(k : ZMod n), haff, by rw [hev j, hkjF], ?_⟩
  rw [hbits a ha]
  rw [Nat.testBit_xor, testBit_fullMask512 ha'] at haM
  cases hp : (packCoord512 ax ay).testBit (a.val - 1)
  · rfl
  · simp [hp] at haM

/-! ## 3. Part 1 — Output-Child Depth `≥ 2` Classification & Depth `≥ 3` on All 256 Output Bits -/

/-- No output gate of an exact `secp256k1` circuit can be a `.const c` gate. -/
theorem secp256k1_exact_output_op_ne_const (C : BoolCircuit 513 256) (hC : SolvesSecpExact C)
    (j : Fin 256) (u : Fin C.size) (hu : C.outputs j = Wire.gate u) (c : Bool) :
    (C.program.lines u).op ≠ Boolean.Op.const c := by
  intro hop
  have hu_eval : ∀ x : ZMod n,
      (C.program.lines u).eval Boolean.interpretation (encodeSecpPoint (x • gen))
        (C.program.eval Boolean.interpretation (encodeSecpPoint (x • gen))) =
      evalBool C (encodeSecpPoint (x • gen)) j := by
    intro x
    rw [Program.lines_eval]
    unfold evalBool Circuit.eval
    rw [Function.comp_apply, hu, Program.trace_gateWire, Program.gateFunction_apply]
  rcases hlu : C.program.lines u with ⟨op, wires⟩
  rw [hlu] at hop
  dsimp only at hop
  subst hop
  cases c
  · obtain ⟨x, _, hout, _⟩ := exists_exact_bit_true_single_true hC j ⟨1, by decide⟩ (by decide)
    have h1 := hu_eval x; rw [hlu, hout] at h1; exact Bool.noConfusion h1
  · obtain ⟨x, _, hout, _⟩ := exists_exact_bit_false_single_false hC j ⟨1, by decide⟩ (by decide)
    have h1 := hu_eval x; rw [hlu, hout] at h1; exact Bool.noConfusion h1

/-- **Output-Child Depth `≥ 2` or Affine-Constant Classification on `secp256k1`:**
For every exact `secp256k1` circuit `C`, every output bit `j : Fin 256` with output gate
`C.outputs j = .gate u`, and every argument wire `w = (C.program.lines u).wires idx` of `u`:
* either `2 ≤ C.program.wireDepths w` (so `w` is an internal gate of depth `≥ 2`),
* or `u` is `.and` and `w` evaluates to `true` on every affine point (`inp 0 = true`),
* or `u` is `.or` and `w` evaluates to `false` on every affine point (`inp 0 = true`). -/
theorem secp256k1_exact_output_child_depth_ge_two_or_const (C : BoolCircuit 513 256)
    (hC : SolvesSecpExact C) (j : Fin 256) (u : Fin C.size) (hu : C.outputs j = Wire.gate u)
    (idx : Fin (Boolean.signature.Arity (C.program.lines u).op)) :
    2 ≤ C.program.wireDepths ((C.program.lines u).wires idx) ∨
    ((C.program.lines u).op = Boolean.Op.and ∧
      ∀ inp : Fin 513 → Bool, inp ⟨0, by decide⟩ = true →
        C.program.trace Boolean.interpretation inp ((C.program.lines u).wires idx) = true) ∨
    ((C.program.lines u).op = Boolean.Op.or ∧
      ∀ inp : Fin 513 → Bool, inp ⟨0, by decide⟩ = true →
        C.program.trace Boolean.interpretation inp ((C.program.lines u).wires idx) = false) := by
  by_cases hd : 2 ≤ C.program.wireDepths ((C.program.lines u).wires idx)
  · exact Or.inl hd
  have hle1 : C.program.wireDepths ((C.program.lines u).wires idx) ≤ 1 := by omega
  have hu_eval : ∀ x : ZMod n,
      (C.program.lines u).eval Boolean.interpretation (encodeSecpPoint (x • gen))
        (C.program.eval Boolean.interpretation (encodeSecpPoint (x • gen))) =
      evalBool C (encodeSecpPoint (x • gen)) j := by
    intro x
    rw [Program.lines_eval]
    unfold evalBool Circuit.eval
    rw [Function.comp_apply, hu, Program.trace_gateWire, Program.gateFunction_apply]
  suffices h : ∀ (line : Line Boolean.signature 513 C.size),
      line = C.program.lines u →
      ∀ (idx' : Fin (Boolean.signature.Arity line.op)),
        C.program.wireDepths (line.wires idx') ≤ 1 →
        (line.op = Boolean.Op.and ∧
          ∀ inp : Fin 513 → Bool, inp ⟨0, by decide⟩ = true →
            C.program.trace Boolean.interpretation inp (line.wires idx') = true) ∨
        (line.op = Boolean.Op.or ∧
          ∀ inp : Fin 513 → Bool, inp ⟨0, by decide⟩ = true →
            C.program.trace Boolean.interpretation inp (line.wires idx') = false) by
    exact Or.inr (h (C.program.lines u) rfl idx hle1)
  rintro ⟨opu, wiresu⟩ hlu idx' hwd
  have hu_eval' : ∀ x : ZMod n,
      Line.eval ⟨opu, wiresu⟩ Boolean.interpretation (encodeSecpPoint (x • gen))
        (C.program.eval Boolean.interpretation (encodeSecpPoint (x • gen))) =
      evalBool C (encodeSecpPoint (x • gen)) j := by
    intro x; rw [hlu]; exact hu_eval x
  cases opu with
  | const _ => exact Fin.elim0 idx'
  | not =>
      have hidx0 : idx' = 0 := Subsingleton.elim idx' 0
      subst hidx0
      have hnot_ev : ∀ x : ZMod n,
          (!(C.program.trace Boolean.interpretation (encodeSecpPoint (x • gen)) (wiresu 0))) =
            evalBool C (encodeSecpPoint (x • gen)) j := fun x => hu_eval' x
      cases depth_le_one_wire_classify_push C.program (wiresu 0) hwd with
      | constFalse hf =>
          obtain ⟨x, haff, hout, _⟩ := exists_exact_bit_false_single_false hC j ⟨1, by decide⟩ (by decide)
          have h1 := hnot_ev x; rw [hf _ haff, hout] at h1; exact Bool.noConfusion h1
      | constTrue ht =>
          obtain ⟨x, haff, hout, _⟩ := exists_exact_bit_true_single_true hC j ⟨1, by decide⟩ (by decide)
          have h1 := hnot_ev x; rw [ht _ haff, hout] at h1; exact Bool.noConfusion h1
      | posCoord a ha hp =>
          obtain ⟨x, haff, hout, hxa⟩ := exists_exact_bit_true_single_true hC j a ha
          have h1 := hnot_ev x; rw [hp _ haff, hxa, hout] at h1; exact Bool.noConfusion h1
      | negCoord a ha hn =>
          obtain ⟨x, haff, hout, hxa, _⟩ := exists_exact_bit_true_pair_false hC j a a ha ha
          have h1 := hnot_ev x; rw [hn _ haff, hxa, hout] at h1; exact Bool.noConfusion h1
      | andCoords a b ha _ hand =>
          obtain ⟨x, haff, hout, hxa⟩ := exists_exact_bit_false_single_false hC j a ha
          have h1 := hnot_ev x; rw [hand _ haff, hxa, Bool.false_and, hout] at h1
          exact Bool.noConfusion h1
      | orCoords a b ha _ hor =>
          obtain ⟨x, haff, hout, hxa⟩ := exists_exact_bit_true_single_true hC j a ha
          have h1 := hnot_ev x; rw [hor _ haff, hxa, Bool.true_or, hout] at h1
          exact Bool.noConfusion h1
  | and =>
      have hand_false_imp : ∀ x : ZMod n,
          C.program.trace Boolean.interpretation (encodeSecpPoint (x • gen)) (wiresu idx') = false →
          evalBool C (encodeSecpPoint (x • gen)) j = false := by
        intro x hf
        have h1 : (C.program.trace Boolean.interpretation (encodeSecpPoint (x • gen)) (wiresu 0) &&
            C.program.trace Boolean.interpretation (encodeSecpPoint (x • gen)) (wiresu 1)) =
            evalBool C (encodeSecpPoint (x • gen)) j := hu_eval' x
        have hidx : idx' = 0 ∨ idx' = 1 := by
          rcases idx' with ⟨v, hv⟩; change v < 2 at hv
          have : v = 0 ∨ v = 1 := by omega
          rcases this with rfl | rfl <;> [left; right] <;> rfl
        rcases hidx with rfl | rfl
        · rw [hf, Bool.false_and] at h1; exact h1.symm
        · rw [hf, Bool.and_false] at h1; exact h1.symm
      cases depth_le_one_wire_classify_push C.program (wiresu idx') hwd with
      | constFalse hf =>
          obtain ⟨x, haff, hout, _⟩ := exists_exact_bit_true_single_true hC j ⟨1, by decide⟩ (by decide)
          have h1 := hand_false_imp x (hf _ haff); rw [hout] at h1; exact Bool.noConfusion h1
      | constTrue ht =>
          exact Or.inl ⟨rfl, ht⟩
      | posCoord a ha hp =>
          obtain ⟨x, haff, hout, hxa, _⟩ := exists_exact_bit_true_pair_false hC j a a ha ha
          have h1 := hand_false_imp x (by rw [hp _ haff, hxa]); rw [hout] at h1
          exact Bool.noConfusion h1
      | negCoord a ha hn =>
          obtain ⟨x, haff, hout, hxa⟩ := exists_exact_bit_true_single_true hC j a ha
          have h1 := hand_false_imp x (by rw [hn _ haff, hxa]; rfl); rw [hout] at h1
          exact Bool.noConfusion h1
      | andCoords a b ha _ hand =>
          obtain ⟨x, haff, hout, hxa, _⟩ := exists_exact_bit_true_pair_false hC j a a ha ha
          have h1 := hand_false_imp x (by rw [hand _ haff, hxa, Bool.false_and]); rw [hout] at h1
          exact Bool.noConfusion h1
      | orCoords a b ha hb hor =>
          obtain ⟨x, haff, hout, hxa, hxb⟩ := exists_exact_bit_true_pair_false hC j a b ha hb
          have h1 := hand_false_imp x (by rw [hor _ haff, hxa, hxb, Bool.false_or]); rw [hout] at h1
          exact Bool.noConfusion h1
  | or =>
      have hor_true_imp : ∀ x : ZMod n,
          C.program.trace Boolean.interpretation (encodeSecpPoint (x • gen)) (wiresu idx') = true →
          evalBool C (encodeSecpPoint (x • gen)) j = true := by
        intro x ht
        have h1 : (C.program.trace Boolean.interpretation (encodeSecpPoint (x • gen)) (wiresu 0) ||
            C.program.trace Boolean.interpretation (encodeSecpPoint (x • gen)) (wiresu 1)) =
            evalBool C (encodeSecpPoint (x • gen)) j := hu_eval' x
        have hidx : idx' = 0 ∨ idx' = 1 := by
          rcases idx' with ⟨v, hv⟩; change v < 2 at hv
          have : v = 0 ∨ v = 1 := by omega
          rcases this with rfl | rfl <;> [left; right] <;> rfl
        rcases hidx with rfl | rfl
        · rw [ht, Bool.true_or] at h1; exact h1.symm
        · rw [ht, Bool.or_true] at h1; exact h1.symm
      cases depth_le_one_wire_classify_push C.program (wiresu idx') hwd with
      | constFalse hf =>
          exact Or.inr ⟨rfl, hf⟩
      | constTrue ht =>
          obtain ⟨x, haff, hout, _⟩ := exists_exact_bit_false_single_false hC j ⟨1, by decide⟩ (by decide)
          have h1 := hor_true_imp x (ht _ haff); rw [hout] at h1; exact Bool.noConfusion h1
      | posCoord a ha hp =>
          obtain ⟨x, haff, hout, hxa, _⟩ := exists_exact_bit_false_pair_true hC j a a ha ha
          have h1 := hor_true_imp x (by rw [hp _ haff, hxa]); rw [hout] at h1
          exact Bool.noConfusion h1
      | negCoord a ha hn =>
          obtain ⟨x, haff, hout, hxa⟩ := exists_exact_bit_false_single_false hC j a ha
          have h1 := hor_true_imp x (by rw [hn _ haff, hxa]; rfl); rw [hout] at h1
          exact Bool.noConfusion h1
      | andCoords a b ha hb hand =>
          obtain ⟨x, haff, hout, hxa, hxb⟩ := exists_exact_bit_false_pair_true hC j a b ha hb
          have h1 := hor_true_imp x (by rw [hand _ haff, hxa, hxb, Bool.true_and]); rw [hout] at h1
          exact Bool.noConfusion h1
      | orCoords a b ha _ hor =>
          obtain ⟨x, haff, hout, hxa, _⟩ := exists_exact_bit_false_pair_true hC j a a ha ha
          have h1 := hor_true_imp x (by rw [hor _ haff, hxa, Bool.true_or]); rw [hout] at h1
          exact Bool.noConfusion h1

/-- Every output gate `u` (`C.outputs j = .gate u`) of an exact `secp256k1` circuit must read at
least one argument wire `.gate v` where `v` is a non-output gate of depth `≥ 2`. -/
theorem secp256k1_exact_output_has_deep_internal_child (C : BoolCircuit 513 256)
    (hC : SolvesSecpExact C) (j : Fin 256) (u : Fin C.size) (hu : C.outputs j = Wire.gate u) :
    ∃ (idx : Fin (Boolean.signature.Arity (C.program.lines u).op)) (v : Fin C.size),
      (C.program.lines u).wires idx = Wire.gate v ∧
      (∀ j' : Fin 256, C.outputs j' ≠ Wire.gate v) ∧
      2 ≤ C.program.depths v := by
  have hex_idx : ∃ idx : Fin (Boolean.signature.Arity (C.program.lines u).op),
      2 ≤ C.program.wireDepths ((C.program.lines u).wires idx) := by
    have hu_eval : ∀ x : ZMod n,
        (C.program.lines u).eval Boolean.interpretation (encodeSecpPoint (x • gen))
          (C.program.eval Boolean.interpretation (encodeSecpPoint (x • gen))) =
        evalBool C (encodeSecpPoint (x • gen)) j := by
      intro x
      rw [Program.lines_eval]
      unfold evalBool Circuit.eval
      rw [Function.comp_apply, hu, Program.trace_gateWire, Program.gateFunction_apply]
    have hcls := secp256k1_exact_output_child_depth_ge_two_or_const C hC j u hu
    suffices h : ∀ (line : Line Boolean.signature 513 C.size) (hlu : line = C.program.lines u),
        (∀ idx : Fin (Boolean.signature.Arity line.op),
          2 ≤ C.program.wireDepths (line.wires idx) ∨
          (line.op = Boolean.Op.and ∧
            ∀ inp : Fin 513 → Bool, inp ⟨0, by decide⟩ = true →
              C.program.trace Boolean.interpretation inp (line.wires idx) = true) ∨
          (line.op = Boolean.Op.or ∧
            ∀ inp : Fin 513 → Bool, inp ⟨0, by decide⟩ = true →
              C.program.trace Boolean.interpretation inp (line.wires idx) = false)) →
        ∃ idx : Fin (Boolean.signature.Arity line.op),
          2 ≤ C.program.wireDepths (line.wires idx) by
      exact h (C.program.lines u) rfl hcls
    rintro ⟨opu, wiresu⟩ hlu hcls'
    have hu_eval' : ∀ x : ZMod n,
        Line.eval ⟨opu, wiresu⟩ Boolean.interpretation (encodeSecpPoint (x • gen))
          (C.program.eval Boolean.interpretation (encodeSecpPoint (x • gen))) =
        evalBool C (encodeSecpPoint (x • gen)) j := by
      intro x; rw [hlu]; exact hu_eval x
    cases opu with
    | const c =>
        have hne := secp256k1_exact_output_op_ne_const C hC j u hu c
        rw [← hlu] at hne
        exact absurd rfl hne
    | not =>
        rcases hcls' 0 with hd | ⟨hbad, _⟩ | ⟨hbad, _⟩
        · exact ⟨0, hd⟩
        · cases hbad
        · cases hbad
    | and =>
        rcases hcls' 0 with hd0 | ⟨_, ht0⟩ | ⟨hbad, _⟩
        · exact ⟨0, hd0⟩
        · rcases hcls' 1 with hd1 | ⟨_, ht1⟩ | ⟨hbad, _⟩
          · exact ⟨1, hd1⟩
          · obtain ⟨x, haff, hout, _⟩ :=
              exists_exact_bit_false_single_false hC j ⟨1, by decide⟩ (by decide)
            have h1 : (C.program.trace Boolean.interpretation (encodeSecpPoint (x • gen)) (wiresu 0) &&
                C.program.trace Boolean.interpretation (encodeSecpPoint (x • gen)) (wiresu 1)) =
                evalBool C (encodeSecpPoint (x • gen)) j := hu_eval' x
            rw [ht0 _ haff, ht1 _ haff, Bool.true_and, hout] at h1
            exact Bool.noConfusion h1
          · cases hbad
        · cases hbad
    | or =>
        rcases hcls' 0 with hd0 | ⟨hbad, _⟩ | ⟨_, hf0⟩
        · exact ⟨0, hd0⟩
        · cases hbad
        · rcases hcls' 1 with hd1 | ⟨hbad, _⟩ | ⟨_, hf1⟩
          · exact ⟨1, hd1⟩
          · cases hbad
          · obtain ⟨x, haff, hout, _⟩ :=
              exists_exact_bit_true_single_true hC j ⟨1, by decide⟩ (by decide)
            have h1 : (C.program.trace Boolean.interpretation (encodeSecpPoint (x • gen)) (wiresu 0) ||
                C.program.trace Boolean.interpretation (encodeSecpPoint (x • gen)) (wiresu 1)) =
                evalBool C (encodeSecpPoint (x • gen)) j := hu_eval' x
            rw [hf0 _ haff, hf1 _ haff, Bool.false_or, hout] at h1
            exact Bool.noConfusion h1
  rcases hex_idx with ⟨idx, hd⟩
  cases hw : (C.program.lines u).wires idx with
  | input a =>
      rw [hw] at hd
      simp [Program.wireDepths] at hd
  | gate v =>
      rw [hw, Program.wireDepths_gateWire] at hd
      refine ⟨idx, v, hw, ?_, hd⟩
      intro j' hj'
      by_cases hjeq : j' = j
      · subst hjeq
        have hlt := program_lines_gate_lt C.program u idx v hw
        rw [hu] at hj'
        cases hj'
        omega
      · exact secp256k1_exact_outputs_independent_set C hC j' j hjeq v u hj' hu idx hw

/-- **Unconditional Concrete `secp256k1` Depth `≥ 3` on EVERY Output Bit:**
Every De Morgan fan-in-2 Boolean circuit `C : BoolCircuit 513 256` solving Bitcoin's `secp256k1`
ECDLP exactly (`SolvesSecpExact C`) must compute EVERY SINGLE ONE of its `256` output bits at
depth at least **`3`** (`∀ j : Fin 256, 3 ≤ C.outputDepths j`). -/
theorem secp256k1_exact_every_output_depth_ge_three (C : BoolCircuit 513 256)
    (hC : SolvesSecpExact C) (j : Fin 256) :
    3 ≤ C.outputDepths j := by
  cases hw : C.outputs j with
  | input k => exact absurd hw (exact_output_ne_input hC j k)
  | gate u =>
      obtain ⟨idx, v, huv, _, hdv⟩ :=
        secp256k1_exact_output_has_deep_internal_child C hC j u hw
      have hle := program_wireDepths_le_of_lines_push C.program u idx
      rw [huv, Program.wireDepths_gateWire] at hle
      simp only [Circuit.outputDepths, Function.comp_apply, hw, Program.wireDepths_gateWire]
      omega

/-- Universally quantified form of `secp256k1_exact_every_output_depth_ge_three`. -/
theorem secp256k1_exact_depth_ge_three_all_outputs (C : BoolCircuit 513 256)
    (hC : SolvesSecpExact C) :
    ∀ j : Fin 256, 3 ≤ C.outputDepths j :=
  secp256k1_exact_every_output_depth_ge_three C hC

/-! ## 4. Part 2 — Lifting the Unconditional Concrete Gate Floor from `384` to `392 ≤ C.size` -/

/-- The `Finset` of output gate indices of `C`. -/
def outputGates (C : BoolCircuit 513 256) : Finset (Fin C.size) :=
  Finset.univ.filter fun u => ∃ j : Fin 256, C.outputs j = Wire.gate u

/-- The `Finset` of internal (non-output) gates of depth `1`. -/
def internalDepthOneGates (C : BoolCircuit 513 256) : Finset (Fin C.size) :=
  Finset.univ.filter fun v =>
    (∀ j : Fin 256, C.outputs j ≠ Wire.gate v) ∧ C.program.depths v = 1

/-- The `Finset` of internal (non-output) gates of depth `≥ 2`. -/
def internalDepthGeTwoGates (C : BoolCircuit 513 256) : Finset (Fin C.size) :=
  Finset.univ.filter fun v =>
    (∀ j : Fin 256, C.outputs j ≠ Wire.gate v) ∧ 2 ≤ C.program.depths v

/-- Internal depth-`≥ 2` gates that read `0` X/Y coordinate input bits (includes all depth-`≥ 2`
unary `.not` gates and all depth-`≥ 2` binary gates whose children are both gates). -/
def internalDepthGeTwoPureGates (C : BoolCircuit 513 256) : Finset (Fin C.size) :=
  (internalDepthGeTwoGates C).filter fun v =>
    ∀ (idx : Fin (Boolean.signature.Arity (C.program.lines v).op)) (a : Fin 513),
      1 ≤ a.val → (C.program.lines v).wires idx ≠ Wire.input a

/-- Internal depth-`1` unary (`.not` / `.const`) gates. -/
def internalDepthOneUnaryGates (C : BoolCircuit 513 256) : Finset (Fin C.size) :=
  (internalDepthOneGates C).filter fun v =>
    Boolean.signature.Arity (C.program.lines v).op ≤ 1

/-- Exact partition of all gates in `C` into output gates, depth-`1` internal gates, and
depth-`≥ 2` internal gates. -/
theorem circuit_size_eq_layer_sum (C : BoolCircuit 513 256) :
    (outputGates C).card + (internalDepthOneGates C).card +
      (internalDepthGeTwoGates C).card = C.size := by
  have hdisj12 : Disjoint (outputGates C) (internalDepthOneGates C) := by
    rw [Finset.disjoint_left]
    intro u hu h1
    rcases (Finset.mem_filter.mp hu).2 with ⟨j, hj⟩
    exact (Finset.mem_filter.mp h1).2.1 j hj
  have hdisj12_3 : Disjoint (outputGates C ∪ internalDepthOneGates C) (internalDepthGeTwoGates C) := by
    rw [Finset.disjoint_left]
    intro u hu h2
    have h2' := (Finset.mem_filter.mp h2).2
    rcases Finset.mem_union.mp hu with hO | hD1
    · rcases (Finset.mem_filter.mp hO).2 with ⟨j, hj⟩
      exact h2'.1 j hj
    · have hd1 := (Finset.mem_filter.mp hD1).2.2
      omega
  have hunion : outputGates C ∪ internalDepthOneGates C ∪ internalDepthGeTwoGates C = Finset.univ := by
    ext v
    simp only [Finset.mem_union, outputGates, internalDepthOneGates, internalDepthGeTwoGates,
      Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
    by_cases hO : ∃ j : Fin 256, C.outputs j = Wire.gate v
    · exact Or.inl (Or.inl hO)
    · push Not at hO
      have hpos := program_depths_pos_push C.program v
      by_cases hd1 : C.program.depths v = 1
      · exact Or.inl (Or.inr ⟨hO, hd1⟩)
      · exact Or.inr ⟨hO, by omega⟩
  rw [← Finset.card_union_of_disjoint hdisj12, ← Finset.card_union_of_disjoint hdisj12_3,
    hunion, Finset.card_univ, Fintype.card_fin]

/-- Every exact `secp256k1` circuit has exactly `256` distinct output gates. -/
theorem secp256k1_exact_outputGates_card (C : BoolCircuit 513 256) (hC : SolvesSecpExact C) :
    (outputGates C).card = 256 := by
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
  have heq : outputGates C = Finset.univ.image g := by
    ext u
    simp only [outputGates, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
    constructor
    · rintro ⟨j, hj⟩
      refine ⟨j, ?_⟩
      rw [hg j] at hj
      cases hj
      rfl
    · rintro ⟨j, rfl⟩
      exact ⟨j, hg j⟩
  rw [heq, Finset.card_image_of_injective _ hginj, Finset.card_univ, Fintype.card_fin]

private theorem encodeSecpPoint_bit0_true_of_ne_zero {x : ZMod n} (hx : x ≠ 0) :
    encodeSecpPoint (x • gen) ⟨0, by decide⟩ = true := by
  have hne : x • gen ≠ 0 := by
    intro h0
    have h0' : x • gen = (0 : ZMod n) • gen := by simpa using h0
    exact hx (smul_gen_bijective.1 h0')
  have hval_ne : (x • gen).1 ≠ 0 := fun h0 => hne (Subtype.ext h0)
  unfold encodeSecpPoint encodeAffinePoint
  cases hpt : (x • gen).1 with
  | zero => exact absurd hpt hval_ne
  | some ax ay hns => rfl

/-- **Sharp `256`-Bit Coordinate Input-Support Floor:**
Because all `n - 1 > 2^255` nonzero affine `secp256k1` points share infinity-flag bit `0 = true`,
every exact `secp256k1` circuit must depend on at least **`256`** distinct X/Y coordinate input
bits (`256 ≤ (C.inputSupport.erase 0).card`), tightening `CircuitFloor2`'s `255` coordinate bound. -/
theorem secp256k1_exact_coordSupport_ge_256 (C : BoolCircuit 513 256) (hC : SolvesSecpExact C) :
    256 ≤ (C.inputSupport.erase ⟨0, by decide⟩).card := by
  let coordSup : Finset (Fin 513) := C.inputSupport.erase ⟨0, by decide⟩
  let nz : Finset (ZMod n) := Finset.univ.erase 0
  let f : {x : ZMod n // x ∈ nz} → (coordSup → Bool) :=
    fun x i => encodeSecpPoint (x.1 • gen) i.1
  have hfinj : Function.Injective f := by
    intro x y hxy
    have hxne : x.1 ≠ 0 := (Finset.mem_erase.mp x.2).1
    have hyne : y.1 ≠ 0 := (Finset.mem_erase.mp y.2).1
    have hagree : ∀ i ∈ (C.inputSupport : Set (Fin 513)),
        encodeSecpPoint (x.1 • gen) i = encodeSecpPoint (y.1 • gen) i := by
      intro i hi
      by_cases hi0 : i = ⟨0, by decide⟩
      · subst hi0
        rw [encodeSecpPoint_bit0_true_of_ne_zero hxne, encodeSecpPoint_bit0_true_of_ne_zero hyne]
      · exact congrFun hxy ⟨i, Finset.mem_erase.mpr ⟨hi0, hi⟩⟩
    have heval : evalBool C (encodeSecpPoint (x.1 • gen)) =
        evalBool C (encodeSecpPoint (y.1 • gen)) :=
      C.dependsOn_eval Boolean.interpretation hagree
    have hx := hC x.1
    have hy := hC y.1
    unfold solvesSecpAt at hx hy
    apply Subtype.ext
    rw [← hx, ← hy, heval]
  have hcard_le : nz.card ≤ 2 ^ coordSup.card := by
    have h1 := Fintype.card_le_of_injective f hfinj
    rw [Fintype.card_coe, Fintype.card_fun, Fintype.card_bool, Fintype.card_coe] at h1
    exact h1
  have hcard_nz : nz.card = n - 1 := by
    dsimp only [nz]
    rw [Finset.card_erase_of_mem (Finset.mem_univ (0 : ZMod n)), Finset.card_univ, ZMod.card]
  rw [hcard_nz] at hcard_le
  have hn_gt : 2 ^ 255 < n - 1 := by decide
  have hpow : 2 ^ 255 < 2 ^ coordSup.card := lt_of_lt_of_le hn_gt hcard_le
  have hlt : 255 < coordSup.card := (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp hpow
  exact Nat.succ_le_of_lt hlt

/-! ### 4a. Distinct-Output Pigeonhole (`256 ≤ |D₂|² + |D₂|`, Hence `16 ≤ |D₂|`) -/

private theorem exists_valid_scalar_diff_bits {j₁ j₂ : Fin 256} (hne : j₁ ≠ j₂) :
    ∃ k : ℕ, 2 ^ 256 - n ≤ k ∧ k < n ∧ k.testBit j₁.val ≠ k.testBit j₂.val := by
  have hne_val : j₁.val ≠ j₂.val := fun h => hne (Fin.ext h)
  by_cases h1 : j₁.val = 255
  · refine ⟨2 ^ 255, by decide, by decide, ?_⟩
    rw [h1, Nat.testBit_two_pow_self]
    have h2 : (2 ^ 255 : ℕ).testBit j₂.val = false := by
      rw [Nat.testBit_two_pow]; exact decide_eq_false (by omega)
    rw [h2]; decide
  · by_cases h2 : j₂.val = 255
    · refine ⟨2 ^ 255, by decide, by decide, ?_⟩
      rw [h2, Nat.testBit_two_pow_self]
      have h1' : (2 ^ 255 : ℕ).testBit j₁.val = false := by
        rw [Nat.testBit_two_pow]; exact decide_eq_false (by omega)
      rw [h1']; decide
    · have hj1_lt : j₁.val < 255 := by have := j₁.isLt; omega
      have hj2_lt : j₂.val < 255 := by have := j₂.isLt; omega
      have hlo : 2 ^ 256 - n ≤ 2 ^ 255 := by decide
      have hpow1_le : 2 ^ j₁.val ≤ 2 ^ 254 := Nat.pow_le_pow_right (by decide) (by omega)
      have hhi : 2 ^ 255 + 2 ^ 254 < n := by decide
      refine ⟨2 ^ 255 + 2 ^ j₁.val, le_trans hlo (Nat.le_add_right _ _),
        lt_of_le_of_lt (Nat.add_le_add_left hpow1_le _) hhi, ?_⟩
      have hor : 2 ^ 255 + 2 ^ j₁.val = 2 ^ 255 ||| 2 ^ j₁.val := by
        have hlt255 : 2 ^ j₁.val < 2 ^ 255 := Nat.pow_lt_pow_right (by decide) hj1_lt
        have hadd : (2 ^ 255 ||| 2 ^ j₁.val) = 2 ^ 255 + 2 ^ j₁.val := by
          apply Nat.eq_of_testBit_eq
          intro t
          rw [Nat.testBit_or, Nat.testBit_two_pow, Nat.testBit_two_pow]
          by_cases ht : t < 255
          · have h255_ne : 255 ≠ t := by omega
            simp only [h255_ne, decide_false, Bool.false_or]
            have hdiv : (2 ^ 255 + 2 ^ j₁.val) / 2 ^ t = 2 ^ (255 - t) + 2 ^ j₁.val / 2 ^ t := by
              have hpow : 2 ^ 255 = 2 ^ t * 2 ^ (255 - t) := by
                rw [← pow_add]; congr 1; omega
              rw [hpow, add_comm, Nat.add_mul_div_left _ _ (Nat.pow_pos (by decide : 0 < 2)),
                add_comm]
            rw [Nat.testBit_eq_decide_div_mod_eq, hdiv]
            have heven : 2 ∣ 2 ^ (255 - t) := dvd_pow_self 2 (by omega)
            rcases heven with ⟨c, hc⟩
            rw [hc, Nat.mul_add_mod_self_left]
            rw [← Nat.testBit_eq_decide_div_mod_eq, Nat.testBit_two_pow]
          · by_cases ht255 : t = 255
            · subst ht255
              have hne1 : j₁.val ≠ 255 := by omega
              simp only [hne1, decide_true, decide_false, Bool.or_false]
              rw [Nat.testBit_eq_decide_div_mod_eq]
              have hdiv : (2 ^ 255 + 2 ^ j₁.val) / 2 ^ 255 = 1 := by
                have hrew : 2 ^ 255 + 2 ^ j₁.val = 2 ^ j₁.val + 2 ^ 255 * 1 := by omega
                rw [hrew, Nat.add_mul_div_left _ _ (Nat.pow_pos (by decide : 0 < 2)),
                  Nat.div_eq_of_lt hlt255, zero_add]
              rw [hdiv]; rfl
            · have hgt : 255 < t := by omega
              have hne1 : j₁.val ≠ t := by omega
              have hne2 : 255 ≠ t := by omega
              simp only [hne1, hne2, decide_false, Bool.false_or]
              have hlt_t : 2 ^ 255 + 2 ^ j₁.val < 2 ^ t := by
                have h256 : 2 ^ 256 ≤ 2 ^ t := Nat.pow_le_pow_right (by decide) (by omega)
                have h255 : 2 ^ 255 + 2 ^ 255 = 2 ^ 256 := by ring
                omega
              exact (testBit_eq_false_of_lt_two_pow hlt_t le_rfl).symm
        exact hadd.symm
      rw [hor, Nat.testBit_or, Nat.testBit_or, Nat.testBit_two_pow, Nat.testBit_two_pow,
        Nat.testBit_two_pow, Nat.testBit_two_pow]
      have h255_1 : 255 ≠ j₁.val := by omega
      have h255_2 : 255 ≠ j₂.val := by omega
      simp [h255_1, h255_2, hne_val]

/-- Semantic decoding of a tag in `(D₂ ×ˢ D₂) ⊕ D₂` on scalar `k`:
* `.inr v` encodes `¬ eval(v)` (`.not` output gate),
* `.inl (v, v)` encodes `eval(v)` (identity / idempotent / affine-const-simplified output gate),
* `.inl (v₁, v₂)` with `v₁ < v₂` encodes `eval(v₁) && eval(v₂)` (`.and` output gate),
* `.inl (v₁, v₂)` with `v₂ < v₁` encodes `eval(v₁) || eval(v₂)` (`.or` output gate). -/
private def evalD2Tag (C : BoolCircuit 513 256)
    (t : (Fin C.size × Fin C.size) ⊕ Fin C.size) (k : ℕ) : Bool :=
  let ev (v : Fin C.size) : Bool :=
    C.program.eval Boolean.interpretation (encodeSecpPoint ((k : ZMod n) • gen)) v
  match t with
  | .inr v => !(ev v)
  | .inl (v₁, v₂) =>
      if v₁ = v₂ then ev v₁
      else if v₁ < v₂ then ev v₁ && ev v₂
      else ev v₁ || ev v₂

/-- **Distinct-Output Pigeonhole on Depth-`≥ 2` Internal Gates (`256 ≤ |D₂|² + |D₂|`):**
Every output bit `j : Fin 256` of an exact `secp256k1` circuit is uniquely determined on valid
scalars `k ∈ [2^256 - n, n)` by a tag in `(D₂ ×ˢ D₂) ⊕ D₂`, whose cardinality is
`|D₂| * |D₂| + |D₂|`. -/
theorem secp256k1_exact_internalDepthGeTwo_sq_add_ge_256 (C : BoolCircuit 513 256)
    (hC : SolvesSecpExact C) :
    256 ≤ (internalDepthGeTwoGates C).card * (internalDepthGeTwoGates C).card +
      (internalDepthGeTwoGates C).card := by
  let D₂ := internalDepthGeTwoGates C
  let T : Finset ((Fin C.size × Fin C.size) ⊕ Fin C.size) :=
    (D₂ ×ˢ D₂).map ⟨Sum.inl, Sum.inl_injective⟩ ∪ D₂.map ⟨Sum.inr, Sum.inr_injective⟩
  have hvalid_aff : ∀ k : ℕ, 2 ^ 256 - n ≤ k → k < n →
      encodeSecpPoint ((k : ZMod n) • gen) ⟨0, by decide⟩ = true := by
    intro k hlo hhi
    apply encodeSecpPoint_bit0_true_of_ne_zero
    intro h0
    have hval := congrArg ZMod.val h0
    rw [ZMod.val_natCast_of_lt hhi, ZMod.val_zero] at hval
    have hpos : 0 < 2 ^ 256 - n := by decide
    omega
  have htag_exists : ∀ j : Fin 256, ∃ t ∈ T,
      ∀ k : ℕ, 2 ^ 256 - n ≤ k → k < n → evalD2Tag C t k = k.testBit j.val := by
    intro j
    cases hu : C.outputs j with
    | input a => exact absurd hu (exact_output_ne_input hC j a)
    | gate u =>
        have hu_eval : ∀ k : ℕ, 2 ^ 256 - n ≤ k → k < n →
            (C.program.lines u).eval Boolean.interpretation
              (encodeSecpPoint ((k : ZMod n) • gen))
              (C.program.eval Boolean.interpretation (encodeSecpPoint ((k : ZMod n) • gen))) =
            k.testBit j.val := by
          intro k hlo hhi
          rw [Program.lines_eval]
          have h := congrFun (evalBool_eq_encodeNat_of_exact hC hlo hhi) j
          simpa [evalBool, Circuit.eval, hu, Program.trace, Wire.elim_gate, encodeNat] using h
        have hwire_in_D2 : ∀ (idx : Fin (Boolean.signature.Arity (C.program.lines u).op)),
            2 ≤ C.program.wireDepths ((C.program.lines u).wires idx) →
            ∃ v ∈ D₂, (C.program.lines u).wires idx = Wire.gate v := by
          intro idx hd
          cases hw : (C.program.lines u).wires idx with
          | input a => rw [hw] at hd; simp [Program.wireDepths] at hd
          | gate v =>
              rw [hw, Program.wireDepths_gateWire] at hd
              refine ⟨v, Finset.mem_filter.mpr ⟨Finset.mem_univ v, ?_, hd⟩, rfl⟩
              intro j' hj'
              by_cases hjeq : j' = j
              · subst hjeq
                have hlt := program_lines_gate_lt C.program u idx v hw
                rw [hu] at hj'
                cases hj'
                omega
              · exact secp256k1_exact_outputs_independent_set C hC j' j hjeq v u hj' hu idx hw
        have hcls := secp256k1_exact_output_child_depth_ge_two_or_const C hC j u hu
        suffices h : ∀ (line : Line Boolean.signature 513 C.size) (hlu : line = C.program.lines u),
            (∀ idx : Fin (Boolean.signature.Arity line.op),
              (∃ v ∈ D₂, line.wires idx = Wire.gate v) ∨
              (line.op = Boolean.Op.and ∧
                ∀ inp : Fin 513 → Bool, inp ⟨0, by decide⟩ = true →
                  C.program.trace Boolean.interpretation inp (line.wires idx) = true) ∨
              (line.op = Boolean.Op.or ∧
                ∀ inp : Fin 513 → Bool, inp ⟨0, by decide⟩ = true →
                  C.program.trace Boolean.interpretation inp (line.wires idx) = false)) →
            ∃ t ∈ T, ∀ k : ℕ, 2 ^ 256 - n ≤ k → k < n → evalD2Tag C t k = k.testBit j.val by
          refine h (C.program.lines u) rfl fun idx => ?_
          rcases hcls idx with hd | hct | hcf
          · exact Or.inl (hwire_in_D2 idx hd)
          · exact Or.inr (Or.inl hct)
          · exact Or.inr (Or.inr hcf)
        rintro ⟨opu, wiresu⟩ hlu hcls'
        dsimp only at hcls'
        have hu_eval' : ∀ k : ℕ, 2 ^ 256 - n ≤ k → k < n →
            Line.eval ⟨opu, wiresu⟩ Boolean.interpretation
              (encodeSecpPoint ((k : ZMod n) • gen))
              (C.program.eval Boolean.interpretation (encodeSecpPoint ((k : ZMod n) • gen))) =
            k.testBit j.val := by
          intro k hlo hhi; rw [hlu]; exact hu_eval k hlo hhi
        cases opu with
        | const c =>
            have hne := secp256k1_exact_output_op_ne_const C hC j u hu c
            rw [← hlu] at hne
            exact absurd rfl hne
        | not =>
            rcases hcls' 0 with ⟨v, hvD, hw0⟩ | ⟨hbad, _⟩ | ⟨hbad, _⟩
            · refine ⟨.inr v, Finset.mem_union_right _ (Finset.mem_map.mpr ⟨v, hvD, rfl⟩), ?_⟩
              intro k hlo hhi
              have h1 := hu_eval' k hlo hhi
              simpa [evalD2Tag, Line.eval, Boolean.interpretation, hw0] using h1
            · cases hbad
            · cases hbad
        | and =>
            have hinl : ∀ v₁ ∈ D₂, ∀ v₂ ∈ D₂, Sum.inl (v₁, v₂) ∈ T := fun v₁ hv₁ v₂ hv₂ =>
              Finset.mem_union_left _
                (Finset.mem_map.mpr ⟨(v₁, v₂), Finset.mem_product.mpr ⟨hv₁, hv₂⟩, rfl⟩)
            rcases hcls' 0 with ⟨v₁, hv₁, hw0⟩ | ⟨_, ht0⟩ | ⟨hbad, _⟩
            · rcases hcls' 1 with ⟨v₂, hv₂, hw1⟩ | ⟨_, ht1⟩ | ⟨hbad, _⟩
              · by_cases heq : v₁ = v₂
                · subst heq
                  refine ⟨.inl (v₁, v₁), hinl v₁ hv₁ v₁ hv₁, ?_⟩
                  intro k hlo hhi
                  have h1 := hu_eval' k hlo hhi
                  simpa [evalD2Tag, Line.eval, Boolean.interpretation, hw0, hw1, Bool.and_self] using h1
                · by_cases hlt : v₁ < v₂
                  · refine ⟨.inl (v₁, v₂), hinl v₁ hv₁ v₂ hv₂, ?_⟩
                    intro k hlo hhi
                    have h1 := hu_eval' k hlo hhi
                    simpa [evalD2Tag, heq, hlt, Line.eval, Boolean.interpretation, hw0, hw1] using h1
                  · have hlt' : v₂ < v₁ := lt_of_le_of_ne (le_of_not_gt hlt) (Ne.symm heq)
                    have hne' : v₂ ≠ v₁ := Ne.symm heq
                    refine ⟨.inl (v₂, v₁), hinl v₂ hv₂ v₁ hv₁, ?_⟩
                    intro k hlo hhi
                    have h1 := hu_eval' k hlo hhi
                    simpa [evalD2Tag, hne', hlt', Line.eval, Boolean.interpretation, hw0, hw1,
                      Bool.and_comm] using h1
              · refine ⟨.inl (v₁, v₁), hinl v₁ hv₁ v₁ hv₁, ?_⟩
                intro k hlo hhi
                have h1 : (C.program.trace Boolean.interpretation (encodeSecpPoint ((k : ZMod n) • gen)) (wiresu 0) &&
                    C.program.trace Boolean.interpretation (encodeSecpPoint ((k : ZMod n) • gen)) (wiresu 1)) =
                    k.testBit j.val := hu_eval' k hlo hhi
                rw [ht1 _ (hvalid_aff k hlo hhi), Bool.and_true, hw0] at h1
                simpa [evalD2Tag, Program.trace] using h1
              · cases hbad
            · rcases hcls' 1 with ⟨v₂, hv₂, hw1⟩ | ⟨_, ht1⟩ | ⟨hbad, _⟩
              · refine ⟨.inl (v₂, v₂), hinl v₂ hv₂ v₂ hv₂, ?_⟩
                intro k hlo hhi
                have h1 : (C.program.trace Boolean.interpretation (encodeSecpPoint ((k : ZMod n) • gen)) (wiresu 0) &&
                    C.program.trace Boolean.interpretation (encodeSecpPoint ((k : ZMod n) • gen)) (wiresu 1)) =
                    k.testBit j.val := hu_eval' k hlo hhi
                rw [ht0 _ (hvalid_aff k hlo hhi), Bool.true_and, hw1] at h1
                simpa [evalD2Tag, Program.trace] using h1
              · obtain ⟨x, haff, hout, _⟩ :=
                  exists_exact_bit_false_single_false hC j ⟨1, by decide⟩ (by decide)
                have h1 : (C.program.trace Boolean.interpretation (encodeSecpPoint (x • gen)) (wiresu 0) &&
                    C.program.trace Boolean.interpretation (encodeSecpPoint (x • gen)) (wiresu 1)) =
                    evalBool C (encodeSecpPoint (x • gen)) j := by
                  have h0 : (C.program.lines u).eval Boolean.interpretation
                      (encodeSecpPoint (x • gen))
                      (C.program.eval Boolean.interpretation (encodeSecpPoint (x • gen))) =
                      evalBool C (encodeSecpPoint (x • gen)) j := by
                    rw [Program.lines_eval]
                    unfold evalBool Circuit.eval
                    rw [Function.comp_apply, hu, Program.trace_gateWire, Program.gateFunction_apply]
                  rw [← hlu] at h0; exact h0
                rw [ht0 _ haff, ht1 _ haff, Bool.true_and, hout] at h1
                exact Bool.noConfusion h1
              · cases hbad
            · cases hbad
        | or =>
            have hinl : ∀ v₁ ∈ D₂, ∀ v₂ ∈ D₂, Sum.inl (v₁, v₂) ∈ T := fun v₁ hv₁ v₂ hv₂ =>
              Finset.mem_union_left _
                (Finset.mem_map.mpr ⟨(v₁, v₂), Finset.mem_product.mpr ⟨hv₁, hv₂⟩, rfl⟩)
            rcases hcls' 0 with ⟨v₁, hv₁, hw0⟩ | ⟨hbad, _⟩ | ⟨_, hf0⟩
            · rcases hcls' 1 with ⟨v₂, hv₂, hw1⟩ | ⟨hbad, _⟩ | ⟨_, hf1⟩
              · by_cases heq : v₁ = v₂
                · subst heq
                  refine ⟨.inl (v₁, v₁), hinl v₁ hv₁ v₁ hv₁, ?_⟩
                  intro k hlo hhi
                  have h1 := hu_eval' k hlo hhi
                  simpa [evalD2Tag, Line.eval, Boolean.interpretation, hw0, hw1, Bool.or_self] using h1
                · by_cases hlt : v₁ < v₂
                  · have hne' : v₂ ≠ v₁ := Ne.symm heq
                    have hnlt' : ¬(v₂ < v₁) := not_lt.mpr (le_of_lt hlt)
                    refine ⟨.inl (v₂, v₁), hinl v₂ hv₂ v₁ hv₁, ?_⟩
                    intro k hlo hhi
                    have h1 := hu_eval' k hlo hhi
                    simpa [evalD2Tag, hne', hnlt', Line.eval, Boolean.interpretation, hw0, hw1,
                      Bool.or_comm] using h1
                  · refine ⟨.inl (v₁, v₂), hinl v₁ hv₁ v₂ hv₂, ?_⟩
                    intro k hlo hhi
                    have h1 := hu_eval' k hlo hhi
                    simpa [evalD2Tag, heq, hlt, Line.eval, Boolean.interpretation, hw0, hw1] using h1
              · cases hbad
              · refine ⟨.inl (v₁, v₁), hinl v₁ hv₁ v₁ hv₁, ?_⟩
                intro k hlo hhi
                have h1 : (C.program.trace Boolean.interpretation (encodeSecpPoint ((k : ZMod n) • gen)) (wiresu 0) ||
                    C.program.trace Boolean.interpretation (encodeSecpPoint ((k : ZMod n) • gen)) (wiresu 1)) =
                    k.testBit j.val := hu_eval' k hlo hhi
                rw [hf1 _ (hvalid_aff k hlo hhi), Bool.or_false, hw0] at h1
                simpa [evalD2Tag, Program.trace] using h1
            · cases hbad
            · rcases hcls' 1 with ⟨v₂, hv₂, hw1⟩ | ⟨hbad, _⟩ | ⟨_, hf1⟩
              · refine ⟨.inl (v₂, v₂), hinl v₂ hv₂ v₂ hv₂, ?_⟩
                intro k hlo hhi
                have h1 : (C.program.trace Boolean.interpretation (encodeSecpPoint ((k : ZMod n) • gen)) (wiresu 0) ||
                    C.program.trace Boolean.interpretation (encodeSecpPoint ((k : ZMod n) • gen)) (wiresu 1)) =
                    k.testBit j.val := hu_eval' k hlo hhi
                rw [hf0 _ (hvalid_aff k hlo hhi), Bool.false_or, hw1] at h1
                simpa [evalD2Tag, Program.trace] using h1
              · cases hbad
              · obtain ⟨x, haff, hout, _⟩ :=
                  exists_exact_bit_true_single_true hC j ⟨1, by decide⟩ (by decide)
                have h1 : (C.program.trace Boolean.interpretation (encodeSecpPoint (x • gen)) (wiresu 0) ||
                    C.program.trace Boolean.interpretation (encodeSecpPoint (x • gen)) (wiresu 1)) =
                    evalBool C (encodeSecpPoint (x • gen)) j := by
                  have h0 : (C.program.lines u).eval Boolean.interpretation
                      (encodeSecpPoint (x • gen))
                      (C.program.eval Boolean.interpretation (encodeSecpPoint (x • gen))) =
                      evalBool C (encodeSecpPoint (x • gen)) j := by
                    rw [Program.lines_eval]
                    unfold evalBool Circuit.eval
                    rw [Function.comp_apply, hu, Program.trace_gateWire, Program.gateFunction_apply]
                  rw [← hlu] at h0; exact h0
                rw [hf0 _ haff, hf1 _ haff, Bool.false_or, hout] at h1
                exact Bool.noConfusion h1
  choose tag htag_mem htag_eval using htag_exists
  have htag_inj : Function.Injective tag := by
    intro j₁ j₂ hEq
    by_contra hne
    obtain ⟨k, hlo, hhi, hdiff⟩ := exists_valid_scalar_diff_bits hne
    have h1 := htag_eval j₁ k hlo hhi
    have h2 := htag_eval j₂ k hlo hhi
    rw [hEq] at h1
    exact hdiff (h1.symm.trans h2)
  have hsub : Finset.univ.image tag ⊆ T := by
    intro t ht
    rcases Finset.mem_image.mp ht with ⟨j, _, rfl⟩
    exact htag_mem j
  have hdisj : Disjoint ((D₂ ×ˢ D₂).map ⟨Sum.inl, Sum.inl_injective⟩)
      (D₂.map ⟨Sum.inr, Sum.inr_injective⟩) := by
    rw [Finset.disjoint_left]
    intro x h1 h2
    simp only [Finset.mem_map, Function.Embedding.coeFn_mk] at h1 h2
    rcases h1 with ⟨_, _, rfl⟩
    rcases h2 with ⟨_, _, hbad⟩
    cases hbad
  have hT_card : T.card = D₂.card * D₂.card + D₂.card := by
    change ((D₂ ×ˢ D₂).map ⟨Sum.inl, Sum.inl_injective⟩ ∪
      D₂.map ⟨Sum.inr, Sum.inr_injective⟩).card = _
    rw [Finset.card_union_of_disjoint hdisj, Finset.card_map, Finset.card_map, Finset.card_product]
  have hle : 256 ≤ T.card := by
    calc 256 = (Finset.univ : Finset (Fin 256)).card := by simp
      _ = (Finset.univ.image tag).card := (Finset.card_image_of_injective _ htag_inj).symm
      _ ≤ T.card := Finset.card_le_card hsub
  rwa [hT_card] at hle

/-- **At Least `16` Depth-`≥ 2` Internal Gates:**
Since `15² + 15 = 240 < 256`, every exact `secp256k1` circuit must have at least **`16`**
non-output gates of depth `≥ 2`. -/
theorem secp256k1_exact_internalDepthGeTwo_ge_16 (C : BoolCircuit 513 256)
    (hC : SolvesSecpExact C) :
    16 ≤ (internalDepthGeTwoGates C).card := by
  have hsq := secp256k1_exact_internalDepthGeTwo_sq_add_ge_256 C hC
  by_contra hlt
  have hle15 : (internalDepthGeTwoGates C).card ≤ 15 := by omega
  have hmul : (internalDepthGeTwoGates C).card * (internalDepthGeTwoGates C).card ≤ 15 * 15 :=
    Nat.mul_le_mul hle15 hle15
  omega

/-! ### 4b. Layer Input-Reading Capacity & Unconditional `392 ≤ C.size` Gate Floor -/

private def directCoordInputs {s : ℕ} (line : Line Boolean.signature 513 s) : Finset (Fin 513) :=
  (Finset.univ.biUnion fun idx : Fin (Boolean.signature.Arity line.op) =>
    match line.wires idx with
    | Wire.input a => {a}
    | Wire.gate _ => ∅).erase ⟨0, by decide⟩

private theorem card_directCoordInputs_le_arity {s : ℕ} (line : Line Boolean.signature 513 s) :
    (directCoordInputs line).card ≤ Boolean.signature.Arity line.op := by
  unfold directCoordInputs
  calc _ ≤ (Finset.univ.biUnion fun idx : Fin (Boolean.signature.Arity line.op) =>
          match line.wires idx with
          | Wire.input a => ({a} : Finset (Fin 513))
          | Wire.gate _ => ∅).card := Finset.card_erase_le
    _ ≤ ∑ idx : Fin (Boolean.signature.Arity line.op),
          (match line.wires idx with
           | Wire.input a => ({a} : Finset (Fin 513))
           | Wire.gate _ => ∅).card := Finset.card_biUnion_le
    _ ≤ ∑ _idx : Fin (Boolean.signature.Arity line.op), 1 := by
        refine Finset.sum_le_sum fun idx _ => ?_
        cases line.wires idx <;> simp
    _ = Boolean.signature.Arity line.op := by simp

private theorem card_directCoordInputs_le_one_of_gate_wire {s : ℕ}
    (line : Line Boolean.signature 513 s)
    (idx₀ : Fin (Boolean.signature.Arity line.op)) (w : Fin s)
    (hw : line.wires idx₀ = Wire.gate w) :
    (directCoordInputs line).card ≤ 1 := by
  unfold directCoordInputs
  have hcard : (Finset.univ.biUnion fun idx : Fin (Boolean.signature.Arity line.op) =>
      match line.wires idx with
      | Wire.input a => ({a} : Finset (Fin 513))
      | Wire.gate _ => ∅).card ≤ 1 := by
    calc _ ≤ ∑ idx : Fin (Boolean.signature.Arity line.op),
            (match line.wires idx with
             | Wire.input a => ({a} : Finset (Fin 513))
             | Wire.gate _ => ∅).card := Finset.card_biUnion_le
      _ ≤ ∑ idx : Fin (Boolean.signature.Arity line.op), if idx = idx₀ then 0 else 1 := by
          refine Finset.sum_le_sum fun idx _ => ?_
          by_cases heq : idx = idx₀
          · subst heq; simp [hw]
          · simp only [heq, ↓reduceIte]
            cases line.wires idx <;> simp
      _ = (Finset.univ.erase idx₀).card := by
          rw [← Finset.sum_erase_add _ _ (Finset.mem_univ idx₀)]
          simp only [↓reduceIte, add_zero]
          have : ∑ idx ∈ Finset.univ.erase idx₀, (if idx = idx₀ then 0 else 1) =
              ∑ _idx ∈ Finset.univ.erase idx₀, 1 := by
            refine Finset.sum_congr rfl fun idx hidx => ?_
            simp [(Finset.mem_erase.mp hidx).1]
          rw [this]; simp
      _ ≤ 1 := by
          rw [Finset.card_erase_of_mem (Finset.mem_univ idx₀), Finset.card_univ, Fintype.card_fin]
          have har : Boolean.signature.Arity line.op ≤ 2 := by cases line.op <;> simp
          omega
  exact le_trans Finset.card_erase_le hcard

private theorem card_directCoordInputs_eq_zero_of_no_coord {s : ℕ}
    (line : Line Boolean.signature 513 s)
    (hno : ∀ (idx : Fin (Boolean.signature.Arity line.op)) (a : Fin 513),
      1 ≤ a.val → line.wires idx ≠ Wire.input a) :
    (directCoordInputs line).card = 0 := by
  rw [Finset.card_eq_zero]
  ext a
  simp only [directCoordInputs, Finset.mem_erase, Finset.mem_biUnion, Finset.mem_univ, true_and,
    Finset.notMem_empty, iff_false, not_and]
  intro ha0 ⟨idx, hmem⟩
  have ha_pos : 1 ≤ a.val := by
    have : a.val ≠ 0 := fun h0 => ha0 (Fin.ext h0)
    omega
  cases hw : line.wires idx with
  | gate _ => rw [hw] at hmem; simp at hmem
  | input b =>
      rw [hw] at hmem
      simp only [Finset.mem_singleton] at hmem
      subst hmem
      exact hno idx a ha_pos hw

private theorem mem_wireSupport_gate_exists_direct_input_push {m s : ℕ}
    (P : Program Boolean.signature m s) (u : Fin s) (a : Fin m)
    (ha : a ∈ P.wireSupport (Wire.gate u)) :
    ∃ (v : Fin s) (idx : Fin (Boolean.signature.Arity (P.lines v).op)),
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

/-- **Layer Input-Reading Capacity Bound:**
Since output gates read `0` coordinate input bits, depth-`1` binary gates read `≤ 2`, depth-`1`
unary gates read `≤ 1`, depth-`≥ 2` mixed gates read `≤ 1`, and depth-`≥ 2` pure gates read `0`,
covering all `≥ 256` coordinate inputs forces
`256 + |D₁_unary| + |D₂_pure| ≤ 2 * |D₁| + |D₂|`. -/
theorem secp256k1_exact_layer_input_capacity (C : BoolCircuit 513 256)
    (hC : SolvesSecpExact C) :
    256 + (internalDepthOneUnaryGates C).card + (internalDepthGeTwoPureGates C).card ≤
      2 * (internalDepthOneGates C).card + (internalDepthGeTwoGates C).card := by
  let D₁ := internalDepthOneGates C
  let D₂ := internalDepthGeTwoGates C
  let D₁U := internalDepthOneUnaryGates C
  let D₂P := internalDepthGeTwoPureGates C
  let coordSup : Finset (Fin 513) := C.inputSupport.erase ⟨0, by decide⟩
  have hcoord : 256 ≤ coordSup.card := secp256k1_exact_coordSupport_ge_256 C hC
  have hsub : coordSup ⊆ (D₁ ∪ D₂).biUnion (fun v => directCoordInputs (C.program.lines v)) := by
    intro a ha
    have ha_ne0 : a ≠ ⟨0, by decide⟩ := (Finset.mem_erase.mp ha).1
    have ha_pos : 1 ≤ a.val := by
      have hne : a.val ≠ 0 := fun h0 => ha_ne0 (Fin.ext h0)
      omega
    have ha_sup : a ∈ C.inputSupport := (Finset.mem_erase.mp ha).2
    obtain ⟨j, hj⟩ := Circuit.mem_inputSupport.mp ha_sup
    cases hw : C.outputs j with
    | input k => exact absurd hw (exact_output_ne_input hC j k)
    | gate u =>
        rw [hw] at hj
        obtain ⟨v, idx, hv⟩ := mem_wireSupport_gate_exists_direct_input_push C.program u a hj
        have hv_no_out : ∀ j' : Fin 256, C.outputs j' ≠ Wire.gate v := by
          intro j' hj'
          exact exact_output_gate_no_coord_input hC j' v hj' idx a ha_pos hv
        have hv_mem : v ∈ D₁ ∪ D₂ := by
          have hpos := program_depths_pos_push C.program v
          by_cases hd1 : C.program.depths v = 1
          · exact Finset.mem_union_left D₂ (Finset.mem_filter.mpr ⟨Finset.mem_univ v, hv_no_out, hd1⟩)
          · exact Finset.mem_union_right D₁ (Finset.mem_filter.mpr ⟨Finset.mem_univ v, hv_no_out, by omega⟩)
        rw [Finset.mem_biUnion]
        refine ⟨v, hv_mem, ?_⟩
        unfold directCoordInputs
        exact Finset.mem_erase.mpr ⟨ha_ne0,
          Finset.mem_biUnion.mpr ⟨idx, Finset.mem_univ idx, by simp [hv]⟩⟩
  have hdisj : Disjoint D₁ D₂ := by
    rw [Finset.disjoint_left]
    intro v h1 h2
    have hd1 := (Finset.mem_filter.mp h1).2.2
    have hd2 := (Finset.mem_filter.mp h2).2.2
    omega
  have hsum_all : coordSup.card ≤
      (∑ v ∈ D₁, (directCoordInputs (C.program.lines v)).card) +
      (∑ v ∈ D₂, (directCoordInputs (C.program.lines v)).card) := by
    calc coordSup.card
        ≤ ((D₁ ∪ D₂).biUnion (fun v => directCoordInputs (C.program.lines v))).card :=
            Finset.card_le_card hsub
      _ ≤ ∑ v ∈ D₁ ∪ D₂, (directCoordInputs (C.program.lines v)).card := Finset.card_biUnion_le
      _ = (∑ v ∈ D₁, (directCoordInputs (C.program.lines v)).card) +
          (∑ v ∈ D₂, (directCoordInputs (C.program.lines v)).card) := Finset.sum_union hdisj
  -- Bound `D₁` contribution: `≤ 2 * |D₁| - |D₁U|`
  have hD1U_sub : D₁U ⊆ D₁ := Finset.filter_subset _ D₁
  have hD1_split :
      (∑ v ∈ D₁, (directCoordInputs (C.program.lines v)).card) =
        (∑ v ∈ D₁U, (directCoordInputs (C.program.lines v)).card) +
        (∑ v ∈ D₁ \ D₁U, (directCoordInputs (C.program.lines v)).card) := by
    rw [← Finset.sum_sdiff hD1U_sub, add_comm]
  have hD1U_sum :
      (∑ v ∈ D₁U, (directCoordInputs (C.program.lines v)).card) ≤ D₁U.card := by
    calc _ ≤ ∑ _v ∈ D₁U, 1 := by
          refine Finset.sum_le_sum fun v hv => ?_
          exact le_trans (card_directCoordInputs_le_arity (C.program.lines v))
            (Finset.mem_filter.mp hv).2
      _ = D₁U.card := by simp
  have hD1B_sum :
      (∑ v ∈ D₁ \ D₁U, (directCoordInputs (C.program.lines v)).card) ≤ 2 * (D₁ \ D₁U).card := by
    calc _ ≤ ∑ _v ∈ D₁ \ D₁U, 2 := by
          refine Finset.sum_le_sum fun v _ => ?_
          have har : Boolean.signature.Arity (C.program.lines v).op ≤ 2 := by
            cases (C.program.lines v).op <;> simp
          exact le_trans (card_directCoordInputs_le_arity (C.program.lines v)) har
      _ = 2 * (D₁ \ D₁U).card := by simp [mul_comm]
  -- Bound `D₂` contribution: `≤ |D₂| - |D₂P|`
  have hD2P_sub : D₂P ⊆ D₂ := Finset.filter_subset _ D₂
  have hD2_split :
      (∑ v ∈ D₂, (directCoordInputs (C.program.lines v)).card) =
        (∑ v ∈ D₂P, (directCoordInputs (C.program.lines v)).card) +
        (∑ v ∈ D₂ \ D₂P, (directCoordInputs (C.program.lines v)).card) := by
    rw [← Finset.sum_sdiff hD2P_sub, add_comm]
  have hD2P_sum :
      (∑ v ∈ D₂P, (directCoordInputs (C.program.lines v)).card) = 0 := by
    refine Finset.sum_eq_zero fun v hv => ?_
    exact card_directCoordInputs_eq_zero_of_no_coord (C.program.lines v)
      (Finset.mem_filter.mp hv).2
  have hD2M_sum :
      (∑ v ∈ D₂ \ D₂P, (directCoordInputs (C.program.lines v)).card) ≤ (D₂ \ D₂P).card := by
    calc _ ≤ ∑ _v ∈ D₂ \ D₂P, 1 := by
          refine Finset.sum_le_sum fun v hv => ?_
          have hv2 : v ∈ D₂ := (Finset.mem_sdiff.mp hv).1
          have hd2 : 2 ≤ C.program.depths v := (Finset.mem_filter.mp hv2).2.2
          obtain ⟨idx₀, w, hw⟩ := exists_gate_wire_of_depth_ge_two_push C.program v hd2
          exact card_directCoordInputs_le_one_of_gate_wire (C.program.lines v) idx₀ w hw
      _ = (D₂ \ D₂P).card := by simp
  have hsdiff1 : (D₁ \ D₁U).card = D₁.card - D₁U.card := Finset.card_sdiff_of_subset hD1U_sub
  have hsdiff2 : (D₂ \ D₂P).card = D₂.card - D₂P.card := Finset.card_sdiff_of_subset hD2P_sub
  have hle1 : D₁U.card ≤ D₁.card := Finset.card_le_card hD1U_sub
  have hle2 : D₂P.card ≤ D₂.card := Finset.card_le_card hD2P_sub
  change 256 + D₁U.card + D₂P.card ≤ 2 * D₁.card + D₂.card
  omega

/-- **Refined Concrete `secp256k1` Gate-Count Lower Bound with Pure-Deep & Unary Accounting:**
Every exact `secp256k1` `BoolCircuit 513 256` satisfies
**`784 + (internalDepthOneUnaryGates C).card + (internalDepthGeTwoPureGates C).card ≤ 2 * C.size`**. -/
theorem secp256k1_exact_size_ge_392_add_pure_and_unary (C : BoolCircuit 513 256)
    (hC : SolvesSecpExact C) :
    784 + (internalDepthOneUnaryGates C).card + (internalDepthGeTwoPureGates C).card ≤
      2 * C.size := by
  have hsum := circuit_size_eq_layer_sum C
  have hO := secp256k1_exact_outputGates_card C hC
  have hD2 := secp256k1_exact_internalDepthGeTwo_ge_16 C hC
  have hcap := secp256k1_exact_layer_input_capacity C hC
  omega

/-- **Refined Concrete `secp256k1` Gate-Count Lower Bound with Pure Depth-`≥ 2` Accounting:**
Every exact `secp256k1` `BoolCircuit 513 256` satisfies
**`784 + (internalDepthGeTwoPureGates C).card ≤ 2 * C.size`**. -/
theorem secp256k1_exact_size_ge_392_add_pure (C : BoolCircuit 513 256)
    (hC : SolvesSecpExact C) :
    784 + (internalDepthGeTwoPureGates C).card ≤ 2 * C.size := by
  have h := secp256k1_exact_size_ge_392_add_pure_and_unary C hC
  omega

/-- **Tightened Unary-Gate Accounting (`+17` over `GateElimFloor.secp256k1_exact_size_ge_384_add_unary`):**
Every exact `secp256k1` `BoolCircuit 513 256` satisfies
**`784 + (internalUnaryGates C).card ≤ 2 * C.size`**. -/
theorem secp256k1_exact_size_ge_392_add_unary (C : BoolCircuit 513 256)
    (hC : SolvesSecpExact C) :
    784 + (internalUnaryGates C).card ≤ 2 * C.size := by
  have hsub : internalUnaryGates C ⊆
      internalDepthOneUnaryGates C ∪ internalDepthGeTwoPureGates C := by
    intro v hv
    have hv' := (Finset.mem_filter.mp hv).2
    have hpos := program_depths_pos_push C.program v
    by_cases hd1 : C.program.depths v = 1
    · refine Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨?_, hv'.2⟩)
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ v, hv'.1, hd1⟩
    · have hd2 : 2 ≤ C.program.depths v := by omega
      refine Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨?_, ?_⟩)
      · exact Finset.mem_filter.mpr ⟨Finset.mem_univ v, hv'.1, hd2⟩
      · intro idx a _ hwa
        obtain ⟨idx₀, w, hw₀⟩ := exists_gate_wire_of_depth_ge_two_push C.program v hd2
        have hidx_eq : idx = idx₀ := by
          apply Fin.ext
          have h1 := idx.isLt
          have h2 := idx₀.isLt
          have har := hv'.2
          omega
        rw [hidx_eq, hw₀] at hwa
        cases hwa
  have hdisj : Disjoint (internalDepthOneUnaryGates C) (internalDepthGeTwoPureGates C) := by
    rw [Finset.disjoint_left]
    intro v h1 h2
    have hd1 := (Finset.mem_filter.mp (Finset.mem_filter.mp h1).1).2.2
    have hd2 := (Finset.mem_filter.mp (Finset.mem_filter.mp h2).1).2.2
    omega
  have hcard_le : (internalUnaryGates C).card ≤
      (internalDepthOneUnaryGates C).card + (internalDepthGeTwoPureGates C).card := by
    calc (internalUnaryGates C).card
        ≤ (internalDepthOneUnaryGates C ∪ internalDepthGeTwoPureGates C).card :=
            Finset.card_le_card hsub
      _ = (internalDepthOneUnaryGates C).card + (internalDepthGeTwoPureGates C).card :=
            Finset.card_union_of_disjoint hdisj
  have hmain := secp256k1_exact_size_ge_392_add_pure_and_unary C hC
  omega

/-- **Headline Unconditional Concrete `secp256k1` Gate Floor (`392 ≤ C.size`):**
Every De Morgan fan-in-2 Boolean circuit `C : BoolCircuit 513 256` solving Bitcoin's `secp256k1`
ECDLP exactly (`SolvesSecpExact C`) MUST have at least **`392`** gates (`392 ≤ C.size`):
`256` distinct output gates, at least `16` internal depth-`≥ 2` gates, and at least `120` further
internal gates to cover all `≥ 256` X/Y coordinate input bits. -/
theorem secp256k1_exact_size_ge_392 (C : BoolCircuit 513 256) (hC : SolvesSecpExact C) :
    392 ≤ C.size := by
  have h := secp256k1_exact_size_ge_392_add_pure_and_unary C hC
  omega

end RhoFloor.ConcreteCircuitPush
