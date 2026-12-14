module

public import Solution
meta import Lean

/-! Compare the standalone `Challenge` interface with the verified `Solution` environment
and audit all transitive axioms. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

#print axioms MMBeyondHalfRM3.alternating_trilinear_bounded_slice_rank_codim_le
#print axioms MMBeyondHalfRM3.rm3_quarter_weight_dichotomy
#print axioms MMBeyondHalfRM3.track23_deg3_mc_f2mm_beyond_half
#print axioms MMBeyondHalfRM3.track23_deg3_mc_f2mm_linear_scale
#print axioms MMBeyondHalfRM3.track23_affine_stepped_above3_beyond_half
#print axioms MMBeyondHalfRM3.track23_affine_stepped_above2_sharp
#print axioms MMBeyondHalfRM3.track23_bounded_rank_deg4_beyond_track12
#print axioms MMBeyondHalfRM3.deg3_single_gate_resists_one_affine_cut
#print axioms MMBeyondHalfRM3.deg3_disjoint_copies_resist_lt_2t_affine_cuts
#print axioms MMBeyondHalfRM3.general_proj_beats_sandwich_wall_by_sqrt_n
#print axioms MMBeyondHalfRM3.coupled_diagonal_extract_half_n
#print axioms MMBeyondHalfRM3.coupled_transpose_extract_half_n
#print axioms MMBeyondHalfRM3.coupled_graph_annihilation_iff_zero

open Lean Elab Command in
#eval show CommandElabM Unit from do
  let envS ← getEnv
  let envC ← Lean.importModules #[{ module := `Challenge }] {}
  let allowedAxioms : List Name := [`propext, `Quot.sound, `Classical.choice]
  let theorems : List Name := [
    `MMBeyondHalfRM3.alternating_trilinear_bounded_slice_rank_codim_le,
    `MMBeyondHalfRM3.rm3_quarter_weight_dichotomy,
    `MMBeyondHalfRM3.track23_deg3_mc_f2mm_beyond_half,
    `MMBeyondHalfRM3.track23_deg3_mc_f2mm_linear_scale,
    `MMBeyondHalfRM3.track23_affine_stepped_above3_beyond_half,
    `MMBeyondHalfRM3.track23_affine_stepped_above2_sharp,
    `MMBeyondHalfRM3.track23_bounded_rank_deg4_beyond_track12,
    `MMBeyondHalfRM3.deg3_single_gate_resists_one_affine_cut,
    `MMBeyondHalfRM3.deg3_disjoint_copies_resist_lt_2t_affine_cuts,
    `MMBeyondHalfRM3.general_proj_beats_sandwich_wall_by_sqrt_n,
    `MMBeyondHalfRM3.coupled_diagonal_extract_half_n,
    `MMBeyondHalfRM3.coupled_transpose_extract_half_n,
    `MMBeyondHalfRM3.coupled_graph_annihilation_iff_zero
  ]
  let defs : List Name := [
    `MMBeyondHalfRM3.MMRectBilinearDecomp,
    `MMBeyondHalfRM3.MMRectBilinearDecomp.U,
    `MMBeyondHalfRM3.MMRectBilinearDecomp.V,
    `MMBeyondHalfRM3.MMRectBilinearDecomp.W,
    `MMBeyondHalfRM3.mmRectBilinearDecomp_schoolbook,
    `MMBeyondHalfRM3.mmRectTensorRank,
    `MMBeyondHalfRM3.mmTensorRank,
    `MMBeyondHalfRM3.f2MMTensorRank,
    `MMBeyondHalfRM3.boolToZ2,
    `MMBeyondHalfRM3.z2ToBool,
    `MMBeyondHalfRM3.MCAffine,
    `MMBeyondHalfRM3.MCAffine.const,
    `MMBeyondHalfRM3.MCAffine.mask,
    `MMBeyondHalfRM3.MCAffine.evalZ2,
    `MMBeyondHalfRM3.MCAffine.eval,
    `MMBeyondHalfRM3.MCGate,
    `MMBeyondHalfRM3.MCGate.lhs,
    `MMBeyondHalfRM3.MCGate.rhs,
    `MMBeyondHalfRM3.MCProgram,
    `MMBeyondHalfRM3.MCCircuit,
    `MMBeyondHalfRM3.MCCircuit.mcSize,
    `MMBeyondHalfRM3.MCCircuit.program,
    `MMBeyondHalfRM3.MCCircuit.outputs,
    `MMBeyondHalfRM3.MCProgram.allWires,
    `MMBeyondHalfRM3.MCProgram.wireZ2,
    `MMBeyondHalfRM3.MCCircuit.eval,
    `MMBeyondHalfRM3.MCCircuit.computes,
    `MMBeyondHalfRM3.f2MMRect,
    `MMBeyondHalfRM3.f2MM,
    `MMBeyondHalfRM3.f2Deriv,
    `MMBeyondHalfRM3.f2DerivIter,
    `MMBeyondHalfRM3.IsDegLe,
    `MMBeyondHalfRM3.IsDegLeProgram,
    `MMBeyondHalfRM3.polarForm,
    `MMBeyondHalfRM3.degLeSubmodule,
    `MMBeyondHalfRM3.degQuotDim,
    `MMBeyondHalfRM3.cubicSpanDim,
    `MMBeyondHalfRM3.deg3WallLeft,
    `MMBeyondHalfRM3.deg3WallRight,
    `MMBeyondHalfRM3.deg3WallFn,
    `MMBeyondHalfRM3.blockProj6,
    `MMBeyondHalfRM3.wtZ2,
    `MMBeyondHalfRM3.IsAffineSteppedAbove,
    `MMBeyondHalfRM3.HasSympHalfRankLe,
    `MMBeyondHalfRM3.IsRankBoundedAbove3
  ]
  let propProjections : List Name := [
    `MMBeyondHalfRM3.MMRectBilinearDecomp.spec
  ]
  let checkAxioms (nm : Name) : CommandElabM Unit := do
    for ax in ← Lean.collectAxioms nm do
      unless allowedAxioms.contains ax do
        throwError "Disallowed foundation {ax} used by {nm} in Solution"
  for nm in defs do
    let some ciC := envC.find? nm
      | throwError "Missing definition in Challenge: {nm}"
    let some ciS := envS.find? nm
      | throwError "Missing definition in Solution: {nm}"
    unless ciC.levelParams == ciS.levelParams && ciC.type == ciS.type do
      throwError "Universe parameters or type differ for definition {nm}"
    unless ciC.value? == ciS.value? do
      throwError "Kernel expression differs for definition {nm}"
    match ciC, ciS with
    | .inductInfo ivC, .inductInfo ivS =>
        unless ivC.numParams == ivS.numParams && ivC.numIndices == ivS.numIndices &&
            ivC.ctors == ivS.ctors do
          throwError "Inductive metadata or constructor list differs for {nm}"
        for ctor in ivC.ctors do
          let some (.ctorInfo ctorC) := envC.find? ctor
            | throwError "Missing constructor in Challenge: {ctor}"
          let some (.ctorInfo ctorS) := envS.find? ctor
            | throwError "Missing constructor in Solution: {ctor}"
          unless ctorC.levelParams == ctorS.levelParams && ctorC.type == ctorS.type &&
              ctorC.numParams == ctorS.numParams && ctorC.numFields == ctorS.numFields do
            throwError "Constructor signature differs for {ctor}"
          checkAxioms ctor
    | .defnInfo _, .defnInfo _ => pure ()
    | _, _ => throwError "Unexpected declaration kind for {nm}"
    checkAxioms nm
  for nm in propProjections do
    let some ciC := envC.find? nm
      | throwError "Missing projection theorem in Challenge: {nm}"
    let some ciS := envS.find? nm
      | throwError "Missing projection theorem in Solution: {nm}"
    unless ciC.levelParams == ciS.levelParams && ciC.type == ciS.type do
      throwError "Universe parameters or type differ for projection theorem {nm}"
    checkAxioms nm
  for nm in theorems do
    let some thmC := envC.find? nm
      | throwError "Missing theorem in Challenge: {nm}"
    let some thmS := envS.find? nm
      | throwError "Missing theorem in Solution: {nm}"
    unless thmC.levelParams == thmS.levelParams && thmC.type == thmS.type do
      throwError "Universe parameters or statement type differ for theorem {nm}"
    checkAxioms nm
  logInfo "Audit OK: all 46 Challenge definitions (45 types/defs/data projections + 1 Prop projection, including all inductive constructors) and 13 headline theorems match Solution identically, and all audited Solution foundations lie in {propext, Classical.choice, Quot.sound}."
