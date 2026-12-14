module

public import Solution
meta import Lean

/-!
Compare the standalone `Challenge` interface with the verified `Solution` environment
and audit all foundations of every shared definition, inductive type & constructor,
structure projection, and all 25 headline theorems (matching `comparator.json` 1-to-1).
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

#print axioms RectAvoidAndHyperbolicGrowth.matmul_surjective_of_codim_le_b_sub_m_add_2
#print axioms RectAvoidAndHyperbolicGrowth.matmul_m3_rect_exact_min_avoid_codim
#print axioms RectAvoidAndHyperbolicGrowth.matmul_rect_sheet_cover_lb_m3
#print axioms RectAvoidAndHyperbolicGrowth.matmul_35_exact_min_avoid_codim
#print axioms RectAvoidAndHyperbolicGrowth.matmul_45_min_avoid_codim_bracket_4_5
#print axioms RectAvoidAndHyperbolicGrowth.matmul_67_min_avoid_codim_bracket_4_6
#print axioms RectAvoidAndHyperbolicGrowth.hyperbolic_b5_fq_wstar_obstruction
#print axioms RectAvoidAndHyperbolicGrowth.hyperbolic_b5_f4_cover_ge_268
#print axioms RectAvoidAndHyperbolicGrowth.hyperbolic_b5_f5_cover_ge_643
#print axioms RectAvoidAndHyperbolicGrowth.hyperbolic_b5_f9_cover_ge_6617
#print axioms RectAvoidAndHyperbolicGrowth.hyperbolic_b5_f13_cover_ge_28678
#print axioms RectAvoidAndHyperbolicGrowth.hyperbolic_f2_affine_sheet_extends_to_dim_b
#print axioms RectAvoidAndHyperbolicGrowth.corradi_subset_bounds
#print axioms RectAvoidAndHyperbolicGrowth.ip_f2_odd_affine_cover_cube_lb
#print axioms RectAvoidAndHyperbolicGrowth.ip_f2_b7_affine_cover_ge_68
#print axioms RectAvoidAndHyperbolicGrowth.ip_f2_b7_full_cube_cover_ge_195
#print axioms RectAvoidAndHyperbolicGrowth.ip_f2_b9_affine_cover_ge_261
#print axioms RectAvoidAndHyperbolicGrowth.ip_f2_b9_full_cube_cover_ge_772
#print axioms RectAvoidAndHyperbolicGrowth.ip_f2_b5_affine19_mult_window
#print axioms RectAvoidAndHyperbolicGrowth.q3_f2_nonlinear_cover_6_wall
#print axioms RectAvoidAndHyperbolicGrowth.res_xor_f4_tblock_q5_seam_cover_ge_268
#print axioms RectAvoidAndHyperbolicGrowth.res_xor_f4_rect_matmul_m3_upgraded_width_and_count
#print axioms RectAvoidAndHyperbolicGrowth.res_xor_f4_matmul_m3_exact_threshold
#print axioms RectAvoidAndHyperbolicGrowth.res_xor_f4_matmul_35_exact_lb
#print axioms RectAvoidAndHyperbolicGrowth.res_xor_f4_matmul_45_upgraded_lb

open Lean Elab Command in
#eval show CommandElabM Unit from do
  let envS ← getEnv
  let envC ← Lean.importModules #[{ module := `Challenge }] {}
  let allowedAxioms : List Name := [`propext, `Quot.sound, `Classical.choice]
  let theoremNames : List Name := [
    `RectAvoidAndHyperbolicGrowth.matmul_surjective_of_codim_le_b_sub_m_add_2,
    `RectAvoidAndHyperbolicGrowth.matmul_m3_rect_exact_min_avoid_codim,
    `RectAvoidAndHyperbolicGrowth.matmul_rect_sheet_cover_lb_m3,
    `RectAvoidAndHyperbolicGrowth.matmul_35_exact_min_avoid_codim,
    `RectAvoidAndHyperbolicGrowth.matmul_45_min_avoid_codim_bracket_4_5,
    `RectAvoidAndHyperbolicGrowth.matmul_67_min_avoid_codim_bracket_4_6,
    `RectAvoidAndHyperbolicGrowth.hyperbolic_b5_fq_wstar_obstruction,
    `RectAvoidAndHyperbolicGrowth.hyperbolic_b5_f4_cover_ge_268,
    `RectAvoidAndHyperbolicGrowth.hyperbolic_b5_f5_cover_ge_643,
    `RectAvoidAndHyperbolicGrowth.hyperbolic_b5_f9_cover_ge_6617,
    `RectAvoidAndHyperbolicGrowth.hyperbolic_b5_f13_cover_ge_28678,
    `RectAvoidAndHyperbolicGrowth.hyperbolic_f2_affine_sheet_extends_to_dim_b,
    `RectAvoidAndHyperbolicGrowth.corradi_subset_bounds,
    `RectAvoidAndHyperbolicGrowth.ip_f2_odd_affine_cover_cube_lb,
    `RectAvoidAndHyperbolicGrowth.ip_f2_b7_affine_cover_ge_68,
    `RectAvoidAndHyperbolicGrowth.ip_f2_b7_full_cube_cover_ge_195,
    `RectAvoidAndHyperbolicGrowth.ip_f2_b9_affine_cover_ge_261,
    `RectAvoidAndHyperbolicGrowth.ip_f2_b9_full_cube_cover_ge_772,
    `RectAvoidAndHyperbolicGrowth.ip_f2_b5_affine19_mult_window,
    `RectAvoidAndHyperbolicGrowth.q3_f2_nonlinear_cover_6_wall,
    `RectAvoidAndHyperbolicGrowth.res_xor_f4_tblock_q5_seam_cover_ge_268,
    `RectAvoidAndHyperbolicGrowth.res_xor_f4_rect_matmul_m3_upgraded_width_and_count,
    `RectAvoidAndHyperbolicGrowth.res_xor_f4_matmul_m3_exact_threshold,
    `RectAvoidAndHyperbolicGrowth.res_xor_f4_matmul_35_exact_lb,
    `RectAvoidAndHyperbolicGrowth.res_xor_f4_matmul_45_upgraded_lb
  ]
  let definitionNames : List Name := [
    `RectAvoidAndHyperbolicGrowth.affineSheetSet,
    `RectAvoidAndHyperbolicGrowth.hyperbolicQ,
    `RectAvoidAndHyperbolicGrowth.F4,
    `RectAvoidAndHyperbolicGrowth.instDecidableEqF4,
    `RectAvoidAndHyperbolicGrowth.F4.add,
    `RectAvoidAndHyperbolicGrowth.F4.mul,
    `RectAvoidAndHyperbolicGrowth.F4.inv,
    `RectAvoidAndHyperbolicGrowth.F4.instZero,
    `RectAvoidAndHyperbolicGrowth.F4.instOne,
    `RectAvoidAndHyperbolicGrowth.F4.instAdd,
    `RectAvoidAndHyperbolicGrowth.F4.instNeg,
    `RectAvoidAndHyperbolicGrowth.F4.instSub,
    `RectAvoidAndHyperbolicGrowth.F4.instMul,
    `RectAvoidAndHyperbolicGrowth.F4.instInv,
    `RectAvoidAndHyperbolicGrowth.F4.instDiv,
    `RectAvoidAndHyperbolicGrowth.F4.instFintype,
    `RectAvoidAndHyperbolicGrowth.F4.instField,
    `RectAvoidAndHyperbolicGrowth.F4.ofZMod2,
    `RectAvoidAndHyperbolicGrowth.F4.instAlgebraZMod2,
    `RectAvoidAndHyperbolicGrowth.LinLit,
    `RectAvoidAndHyperbolicGrowth.LinLit.coeff,
    `RectAvoidAndHyperbolicGrowth.LinLit.rhs,
    `RectAvoidAndHyperbolicGrowth.evalLin,
    `RectAvoidAndHyperbolicGrowth.isFalsified,
    `RectAvoidAndHyperbolicGrowth.sheet,
    `RectAvoidAndHyperbolicGrowth.variety,
    `RectAvoidAndHyperbolicGrowth.KSoundEncoding,
    `RectAvoidAndHyperbolicGrowth.GhostRefStep,
    `RectAvoidAndHyperbolicGrowth.IsBinaryGhostStep,
    `RectAvoidAndHyperbolicGrowth.IsFirstCaptureSeamStep,
    `RectAvoidAndHyperbolicGrowth.GhostRefutation,
    `RectAvoidAndHyperbolicGrowth.GhostRefutation.lines,
    `RectAvoidAndHyperbolicGrowth.clauseDir,
    `RectAvoidAndHyperbolicGrowth.vecToMatPairEquiv,
    `RectAvoidAndHyperbolicGrowth.rectMatmulUnsatPoly
  ]
  let propProjections : List Name := [
    `RectAvoidAndHyperbolicGrowth.F4.instNontrivial,
    `RectAvoidAndHyperbolicGrowth.GhostRefutation.valid,
    `RectAvoidAndHyperbolicGrowth.GhostRefutation.refutes
  ]
  let checkAxiomsIn (env : Environment) (label : String) (nm : Name) : CommandElabM Unit := do
    let axs ← withoutModifyingEnv do
      setEnv env
      Lean.collectAxioms nm
    for ax in axs do
      unless allowedAxioms.contains ax do
        throwError "Disallowed foundation {ax} used by {nm} in {label}"
  for nm in definitionNames do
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
          checkAxiomsIn envS "Solution" ctor
          checkAxiomsIn envC "Challenge" ctor
    | .defnInfo _, .defnInfo _ => pure ()
    | _, _ => throwError "Unexpected declaration kind for {nm}"
    checkAxiomsIn envS "Solution" nm
    checkAxiomsIn envC "Challenge" nm
  for nm in propProjections do
    let some ciC := envC.find? nm
      | throwError "Missing projection theorem in Challenge: {nm}"
    let some ciS := envS.find? nm
      | throwError "Missing projection theorem in Solution: {nm}"
    unless ciC.levelParams == ciS.levelParams && ciC.type == ciS.type do
      throwError "Universe parameters or type differ for projection theorem {nm}"
    checkAxiomsIn envS "Solution" nm
    checkAxiomsIn envC "Challenge" nm
  for nm in theoremNames do
    let some thmC := envC.find? nm
      | throwError "Missing theorem in Challenge: {nm}"
    let some thmS := envS.find? nm
      | throwError "Missing theorem in Solution: {nm}"
    unless thmC.levelParams == thmS.levelParams && thmC.type == thmS.type do
      throwError "Universe parameters or statement type differ for theorem {nm}"
    checkAxiomsIn envS "Solution" nm
  logInfo s!"Audit OK: all {definitionNames.length} Challenge definitions (matching comparator.json 1-to-1, including all inductive constructors & non-Prop structure projections), all {propProjections.length} Prop structure projections/instances, and all {theoremNames.length} headline theorem_names (matching comparator.json 1-to-1) match Solution identically, and all audited Challenge definitions and Solution foundations lie strictly in {allowedAxioms}."
