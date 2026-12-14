module

public import Solution
meta import Lean

/-! Compare the standalone `Challenge` interface with the verified `Solution` environment
and audit all transitive axioms. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

#print axioms HyperbolicResXor.sheet_mono_of_bool_sheet_mono
#print axioms HyperbolicResXor.leak_res_eq
#print axioms HyperbolicResXor.leak_lin_eq
#print axioms HyperbolicResXor.leak_sem2_eq
#print axioms HyperbolicResXor.seam_conservation_cover
#print axioms HyperbolicResXor.refutation_inputClauses_cover_bool
#print axioms HyperbolicResXor.sheet_eq_affine_and_codim_invariance
#print axioms HyperbolicResXor.f4_hyperbolic_b3_exact_cover_20
#print axioms HyperbolicResXor.res_xor_f4_q3_seam_cover_ge_20
#print axioms HyperbolicResXor.res_xor_f4_q3_unconfined_wall
#print axioms HyperbolicResXor.exists_satisfiable_confined_tblock_seam_refutation
#print axioms HyperbolicResXor.exists_satisfiable_confined_q3_seam_refutation
#print axioms HyperbolicResXor.res_xor_f4_rect_matmul_unconditional_width_and_count
#print axioms HyperbolicResXor.res_xor_f4_rect_matmul_f4_cover_ge_four_pow
#print axioms HyperbolicResXor.f4_matmul_m2_exact_threshold
#print axioms HyperbolicResXor.affine_sheet_in_prod_decouples
#print axioms HyperbolicResXor.hyperbolic_prod_cover_lb_general
#print axioms HyperbolicResXor.res_xor_f4_tblock_q3_seam_cover_ge
#print axioms HyperbolicResXor.hyperbolic_b3_prod_submultiplicative_wall_f2
#print axioms HyperbolicResXor.hyperbolic_max_ts_inter_parity
#print axioms HyperbolicResXor.hyperbolic_odd_fq_linear_cover_ineq
#print axioms HyperbolicResXor.hyperbolic_odd_fq_affine_cover_ineq
#print axioms HyperbolicResXor.hyperbolic_b5_f3_cover_ge_88
#print axioms HyperbolicResXor.hyperbolic_b5_f4_cover_ge_267
#print axioms HyperbolicResXor.res_xor_f4_tblock_q5_seam_cover_ge
#print axioms HyperbolicResXor.ip_f2_b5_linear_cover_exact_20
#print axioms HyperbolicResXor.hyperbolic_no_dim_b_sheet_in_nonzero_fiber
#print axioms HyperbolicResXor.ip_f2_odd_affine_cover_ge_2pow2k_add_3
#print axioms HyperbolicResXor.ip_f2_b5_affine_cover_bracket_19_20
#print axioms HyperbolicResXor.ip_f2_b5_full_cube_cover_bracket_50_51
#print axioms HyperbolicResXor.matmul_34_surjective_of_codim_le_3
#print axioms HyperbolicResXor.matmul_34_exact_min_avoid_codim
#print axioms HyperbolicResXor.matmul_34_sheet_cover_lb
#print axioms HyperbolicResXor.res_xor_f4_matmul_34_upgraded_lb

open Lean Elab Command in
#eval show CommandElabM Unit from do
  let envS ← getEnv
  let envC ← Lean.importModules #[{ module := `Challenge }] {}
  let allowedAxioms : List Name := [`propext, `Quot.sound, `Classical.choice]
  let theoremNames : List Name := [
    `HyperbolicResXor.sheet_mono_of_bool_sheet_mono,
    `HyperbolicResXor.leak_res_eq,
    `HyperbolicResXor.leak_lin_eq,
    `HyperbolicResXor.leak_sem2_eq,
    `HyperbolicResXor.seam_conservation_cover,
    `HyperbolicResXor.refutation_inputClauses_cover_bool,
    `HyperbolicResXor.sheet_eq_affine_and_codim_invariance,
    `HyperbolicResXor.f4_hyperbolic_b3_exact_cover_20,
    `HyperbolicResXor.res_xor_f4_q3_seam_cover_ge_20,
    `HyperbolicResXor.res_xor_f4_q3_unconfined_wall,
    `HyperbolicResXor.exists_satisfiable_confined_tblock_seam_refutation,
    `HyperbolicResXor.exists_satisfiable_confined_q3_seam_refutation,
    `HyperbolicResXor.res_xor_f4_rect_matmul_unconditional_width_and_count,
    `HyperbolicResXor.res_xor_f4_rect_matmul_f4_cover_ge_four_pow,
    `HyperbolicResXor.f4_matmul_m2_exact_threshold,
    `HyperbolicResXor.affine_sheet_in_prod_decouples,
    `HyperbolicResXor.hyperbolic_prod_cover_lb_general,
    `HyperbolicResXor.res_xor_f4_tblock_q3_seam_cover_ge,
    `HyperbolicResXor.hyperbolic_b3_prod_submultiplicative_wall_f2,
    `HyperbolicResXor.hyperbolic_max_ts_inter_parity,
    `HyperbolicResXor.hyperbolic_odd_fq_linear_cover_ineq,
    `HyperbolicResXor.hyperbolic_odd_fq_affine_cover_ineq,
    `HyperbolicResXor.hyperbolic_b5_f3_cover_ge_88,
    `HyperbolicResXor.hyperbolic_b5_f4_cover_ge_267,
    `HyperbolicResXor.res_xor_f4_tblock_q5_seam_cover_ge,
    `HyperbolicResXor.ip_f2_b5_linear_cover_exact_20,
    `HyperbolicResXor.hyperbolic_no_dim_b_sheet_in_nonzero_fiber,
    `HyperbolicResXor.ip_f2_odd_affine_cover_ge_2pow2k_add_3,
    `HyperbolicResXor.ip_f2_b5_affine_cover_bracket_19_20,
    `HyperbolicResXor.ip_f2_b5_full_cube_cover_bracket_50_51,
    `HyperbolicResXor.matmul_34_surjective_of_codim_le_3,
    `HyperbolicResXor.matmul_34_exact_min_avoid_codim,
    `HyperbolicResXor.matmul_34_sheet_cover_lb,
    `HyperbolicResXor.res_xor_f4_matmul_34_upgraded_lb
  ]
  let definitionNames : List Name := [
    `HyperbolicResXor.affineSheetSet,
    `HyperbolicResXor.hyperbolicQ,
    `HyperbolicResXor.stdW0,
    `HyperbolicResXor.F4,
    `HyperbolicResXor.instDecidableEqF4,
    `HyperbolicResXor.F4.add,
    `HyperbolicResXor.F4.mul,
    `HyperbolicResXor.F4.inv,
    `HyperbolicResXor.F4.instZero,
    `HyperbolicResXor.F4.instOne,
    `HyperbolicResXor.F4.instAdd,
    `HyperbolicResXor.F4.instNeg,
    `HyperbolicResXor.F4.instSub,
    `HyperbolicResXor.F4.instMul,
    `HyperbolicResXor.F4.instInv,
    `HyperbolicResXor.F4.instDiv,
    `HyperbolicResXor.F4.instFintype,
    `HyperbolicResXor.F4.instField,
    `HyperbolicResXor.F4.ofZMod2,
    `HyperbolicResXor.F4.instAlgebraZMod2,
    `HyperbolicResXor.LinLit,
    `HyperbolicResXor.LinLit.coeff,
    `HyperbolicResXor.LinLit.rhs,
    `HyperbolicResXor.evalLin,
    `HyperbolicResXor.isFalsified,
    `HyperbolicResXor.sheet,
    `HyperbolicResXor.isBooleanVal,
    `HyperbolicResXor.variety,
    `HyperbolicResXor.KSoundEncoding,
    `HyperbolicResXor.GhostRefStep,
    `HyperbolicResXor.IsBinaryGhostStep,
    `HyperbolicResXor.IsFirstCaptureSeamStep,
    `HyperbolicResXor.GhostRefutation,
    `HyperbolicResXor.GhostRefutation.lines,
    `HyperbolicResXor.clauseDir,
    `HyperbolicResXor.vecToMatPairEquiv,
    `HyperbolicResXor.rectMatmulUnsatPoly
  ]
  let propProjections : List Name := [
    `HyperbolicResXor.F4.instNontrivial,
    `HyperbolicResXor.GhostRefutation.valid,
    `HyperbolicResXor.GhostRefutation.refutes
  ]
  let checkAxioms (nm : Name) : CommandElabM Unit := do
    for ax in ← Lean.collectAxioms nm do
      unless allowedAxioms.contains ax do
        throwError "Disallowed foundation {ax} used by {nm} in Solution"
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
  for nm in theoremNames do
    let some thmC := envC.find? nm
      | throwError "Missing theorem in Challenge: {nm}"
    let some thmS := envS.find? nm
      | throwError "Missing theorem in Solution: {nm}"
    unless thmC.levelParams == thmS.levelParams && thmC.type == thmS.type do
      throwError "Universe parameters or statement type differ for theorem {nm}"
    checkAxioms nm
  logInfo "Audit OK: all 40 Challenge definitions (37 definition_names matching comparator.json 1-to-1 + 3 Prop projections/instances, including all inductive constructors) and all 34 headline theorem_names (matching comparator.json 1-to-1) match Solution identically, and all audited Solution foundations lie in {propext, Classical.choice, Quot.sound}."
