module

public import ModMulMC

/-!
# Solution Module for `modmul-mc-secp-p521`

Exports complete, pure-kernel verified proofs of all 18 headline theorems stated in `Challenge.lean`
under the exact same declaration names and syntactically identical types in namespace `ModMulMC`.
-/

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace ModMulMC

open scoped BigOperators

/-! ### Section 1 — Full-`B₂` Bridge, ANF Degree Filtration (`MC ≥ D + r - 2`), & Exact Sharpness -/

/-- Exact pointwise simulation of any full 16-gate `B₂` circuit by an unrestricted `MCCircuit`
with `mcSize = B.nonlinearGateCount`. -/
theorem b2_to_mc_simulation {n m : ℕ} (B : B2Circuit n m) :
    ∃ C : MCCircuit n m, C.mcSize = B.nonlinearGateCount ∧ ∀ x, C.eval x = B.eval x :=
  Proofs.b2_to_mc_simulation B

/-- Every wire of any `g`-AND `MCProgram` has ANF degree `≤ g + 1`. -/
theorem mcProgram_wire_mem_polyLe :
    ∀ (g n : ℕ) (P : MCProgram n g) (i : Fin (n + g)),
      (fun x => boolToZ2 (P.evalWires x i)) ∈ PolyLe n (g + 1) :=
  Proofs.mcProgram_wire_mem_polyLe

/-- Gate `t` (`0`-indexed) of any `MCProgram` has ANF degree `≤ t + 2`. -/
theorem mcProgram_gate_mem_polyLe {n : ℕ} :
    ∀ {g : ℕ} (P : MCProgram n g) (t : Fin g),
      (fun x => boolToZ2 (P.evalWires x (Fin.natAdd n t))) ∈ PolyLe n (t.1 + 2) :=
  Proofs.mcProgram_gate_mem_polyLe

/-- Every coordinate face `F` of dimension `> d` annihilates every function in `PolyLe N d`. -/
theorem faceSum_eq_zero_of_mem_polyLe {N d : ℕ} (F : CoordFace N) {f : F2Fun N}
    (hf : f ∈ PolyLe N d) (hd : d < F.dim) :
    faceSum F f = 0 :=
  Proofs.faceSum_eq_zero_of_mem_polyLe F hf hd

/-- Master promise-domain degree-filtration lower bound: for any promise `P`, any family of `K`
coordinate faces inside `P` of dimension `≥ D` (`D ≥ 2`), and any unrestricted `MCCircuit`
computing `func` on `P`, the `𝔽₂`-rank of the face-parity rows is at most `C.mcSize - (D - 2)`. -/
theorem mc_ge_of_face_rowSpan_finrank {N m K D : ℕ} (hD : 2 ≤ D)
    (P : (Fin N → Bool) → Prop) (func : (Fin N → Bool) → Fin m → Bool)
    (faces : Fin K → CoordFace N)
    (hDim : ∀ a : Fin K, D ≤ (faces a).dim)
    (hDom : ∀ a : Fin K, ∀ x ∈ facePoints (faces a), P x)
    (C : MCCircuit N m) (hC : C.computesOn P func) :
    Module.finrank (ZMod 2) (Submodule.span (ZMod 2) (Set.range fun a => faceRow (faces a) func)) ≤
      C.mcSize - (D - 2) :=
  Proofs.mc_ge_of_face_rowSpan_finrank hD P func faces hDim hDom C hC

/-- Promise-domain multiplicative-complexity lower bound `D + r - 2 ≤ C.mcSize` whenever the
face-parity rows on `≥ D`-dimensional faces inside `P` have binary rank `≥ r ≥ 1`. -/
theorem mc_ge_add_sub_two_of_face_rank {N m K D r : ℕ} (hD : 2 ≤ D) (hr1 : 1 ≤ r)
    (P : (Fin N → Bool) → Prop) (func : (Fin N → Bool) → Fin m → Bool)
    (faces : Fin K → CoordFace N)
    (hDim : ∀ a : Fin K, D ≤ (faces a).dim)
    (hDom : ∀ a : Fin K, ∀ x ∈ facePoints (faces a), P x)
    (hr : r ≤ Module.finrank (ZMod 2) (Submodule.span (ZMod 2) (Set.range fun a => faceRow (faces a) func)))
    (C : MCCircuit N m) (hC : C.computesOn P func) :
    D + r - 2 ≤ C.mcSize :=
  Proofs.mc_ge_add_sub_two_of_face_rank hD hr1 P func faces hDim hDom hr C hC

/-- Full-rank specialization `D + m - 2 ≤ C.mcSize` when the face-parity rows span `Fin m → 𝔽₂`. -/
theorem mc_ge_of_face_full_span {N m K D : ℕ} (hD : 2 ≤ D) (hm : 1 ≤ m)
    (P : (Fin N → Bool) → Prop) (func : (Fin N → Bool) → Fin m → Bool)
    (faces : Fin K → CoordFace N)
    (hDim : ∀ a : Fin K, D ≤ (faces a).dim)
    (hDom : ∀ a : Fin K, ∀ x ∈ facePoints (faces a), P x)
    (hSpan : Submodule.span (ZMod 2) (Set.range fun a => faceRow (faces a) func) = ⊤)
    (C : MCCircuit N m) (hC : C.computesOn P func) :
    D + m - 2 ≤ C.mcSize :=
  Proofs.mc_ge_of_face_full_span hD hm P func faces hDim hDom hSpan C hC

/-- Full-`B₂` transfer `D + m - 2 ≤ B.nonlinearGateCount` when the face-parity rows span `Fin m → 𝔽₂`. -/
theorem b2_nl_ge_of_face_full_span {N m K D : ℕ} (hD : 2 ≤ D) (hm : 1 ≤ m)
    (P : (Fin N → Bool) → Prop) (func : (Fin N → Bool) → Fin m → Bool)
    (faces : Fin K → CoordFace N)
    (hDim : ∀ a : Fin K, D ≤ (faces a).dim)
    (hDom : ∀ a : Fin K, ∀ x ∈ facePoints (faces a), P x)
    (hSpan : Submodule.span (ZMod 2) (Set.range fun a => faceRow (faces a) func) = ⊤)
    (B : B2Circuit N m) (hB : B.computesOn P func) :
    D + m - 2 ≤ B.nonlinearGateCount :=
  Proofs.b2_nl_ge_of_face_full_span hD hm P func faces hDim hDom hSpan B hB

/-- Exact sharpness of `MC ≥ D + r - 2`: for every `D ≥ 2` and `r ≥ 1`, `sharpTarget D r` is
computed by an `MCCircuit` with `D + r - 2` AND gates and requires at least `D + r - 2` AND gates. -/
theorem sharpness_degree_filtration_exact (D r : ℕ) (hD : 2 ≤ D) (hr : 1 ≤ r) :
    (∃ C : MCCircuit ((D - 1) + r) r, C.mcSize = D + r - 2 ∧ C.computes (sharpTarget D r)) ∧
    (∀ C : MCCircuit ((D - 1) + r) r, C.computes (sharpTarget D r) → D + r - 2 ≤ C.mcSize) :=
  Proofs.sharpness_degree_filtration_exact D r hD hr

/-! ### Section 2 — Flagship Target 1: Literal NIST `P-521` Modular Multiplication (`MC ≥ 1,052`) -/

/-- Literal NIST `P-521` modular multiplication (`MCCircuit`, canonical valid pairs `0 ≤ x, y < 2^521 - 1`):
every unrestricted AND/XOR/1 circuit requires at least `1,052` AND gates. -/
theorem p521_modMul_mc_ge_1052_on_valid (C : MCCircuit (521 + 521) 521)
    (hC : C.computesOn ValidP521Pair p521MulBits) :
    1052 ≤ C.mcSize :=
  Proofs.p521_modMul_mc_ge_1052_on_valid C hC

/-- Literal NIST `P-521` modular multiplication (`MCCircuit`, total domain): every unrestricted
AND/XOR/1 circuit requires at least `1,052` AND gates. -/
theorem p521_modMul_mc_ge_1052 (C : MCCircuit (521 + 521) 521)
    (hC : C.computes p521MulBits) :
    1052 ≤ C.mcSize :=
  Proofs.p521_modMul_mc_ge_1052 C hC

/-- Literal NIST `P-521` modular multiplication (full 16-gate `B₂`, canonical valid pairs): every
unrestricted `B₂` circuit requires at least `1,052` nonlinear AND-type gates. -/
theorem p521_modMul_b2_nl_ge_1052_on_valid (B : B2Circuit (521 + 521) 521)
    (hB : B.computesOn ValidP521Pair p521MulBits) :
    1052 ≤ B.nonlinearGateCount :=
  Proofs.p521_modMul_b2_nl_ge_1052_on_valid B hB

/-- Literal NIST `P-521` modular multiplication (full 16-gate `B₂`, total domain): every
unrestricted `B₂` circuit requires at least `1,052` nonlinear AND-type gates. -/
theorem p521_modMul_b2_nl_ge_1052 (B : B2Circuit (521 + 521) 521)
    (hB : B.computes p521MulBits) :
    1052 ≤ B.nonlinearGateCount :=
  Proofs.p521_modMul_b2_nl_ge_1052 B hB

/-! ### Section 3 — Flagship Target 2: Literal Bitcoin `secp256k1` Modular Multiplication (`MC ≥ 515`) -/

/-- Literal Bitcoin `secp256k1` modular multiplication (`MCCircuit`, canonical valid pairs
`0 ≤ x, y < 2^256 - 2^32 - 977`): every unrestricted AND/XOR/1 circuit requires at least `515` AND gates. -/
theorem secp256k1_modMul_mc_ge_515_on_valid (C : MCCircuit (256 + 256) 256)
    (hC : C.computesOn ValidSecp256k1Pair secp256k1MulBits) :
    515 ≤ C.mcSize :=
  Proofs.secp256k1_modMul_mc_ge_515_on_valid C hC

/-- Literal Bitcoin `secp256k1` modular multiplication (`MCCircuit`, total domain): every
unrestricted AND/XOR/1 circuit requires at least `515` AND gates. -/
theorem secp256k1_modMul_mc_ge_515 (C : MCCircuit (256 + 256) 256)
    (hC : C.computes secp256k1MulBits) :
    515 ≤ C.mcSize :=
  Proofs.secp256k1_modMul_mc_ge_515 C hC

/-- Literal Bitcoin `secp256k1` modular multiplication (full 16-gate `B₂`, canonical valid pairs):
every unrestricted `B₂` circuit requires at least `515` nonlinear AND-type gates. -/
theorem secp256k1_modMul_b2_nl_ge_515_on_valid (B : B2Circuit (256 + 256) 256)
    (hB : B.computesOn ValidSecp256k1Pair secp256k1MulBits) :
    515 ≤ B.nonlinearGateCount :=
  Proofs.secp256k1_modMul_b2_nl_ge_515_on_valid B hB

/-- Literal Bitcoin `secp256k1` modular multiplication (full 16-gate `B₂`, total domain): every
unrestricted `B₂` circuit requires at least `515` nonlinear AND-type gates. -/
theorem secp256k1_modMul_b2_nl_ge_515 (B : B2Circuit (256 + 256) 256)
    (hB : B.computes secp256k1MulBits) :
    515 ≤ B.nonlinearGateCount :=
  Proofs.secp256k1_modMul_b2_nl_ge_515 B hB

/-! ### Section 4 — Unified Master Capstone -/

/-- Unified Track 28 master theorem bundling NIST `P-521` (`MC ≥ 1,052`, `B₂ NL ≥ 1,052`),
Bitcoin `secp256k1` (`MC ≥ 515`, `B₂ NL ≥ 515`), and exact degree-filtration sharpness
(`MC = D + r - 2` for all `D ≥ 2, r ≥ 1`). -/
theorem track28_modmul_mc_master :
    (∀ C : MCCircuit (521 + 521) 521, C.computesOn ValidP521Pair p521MulBits → 1052 ≤ C.mcSize) ∧
    (∀ B : B2Circuit (521 + 521) 521, B.computesOn ValidP521Pair p521MulBits → 1052 ≤ B.nonlinearGateCount) ∧
    (∀ C : MCCircuit (256 + 256) 256, C.computesOn ValidSecp256k1Pair secp256k1MulBits → 515 ≤ C.mcSize) ∧
    (∀ B : B2Circuit (256 + 256) 256, B.computesOn ValidSecp256k1Pair secp256k1MulBits → 515 ≤ B.nonlinearGateCount) ∧
    (∀ D r : ℕ, 2 ≤ D → 1 ≤ r →
      (∃ C : MCCircuit ((D - 1) + r) r, C.mcSize = D + r - 2 ∧ C.computes (sharpTarget D r)) ∧
      (∀ C : MCCircuit ((D - 1) + r) r, C.computes (sharpTarget D r) → D + r - 2 ≤ C.mcSize)) :=
  Proofs.track28_modmul_mc_master

end ModMulMC
