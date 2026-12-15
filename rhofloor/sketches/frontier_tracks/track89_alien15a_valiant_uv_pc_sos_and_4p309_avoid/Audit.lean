import Lean

open Lean Meta Elab Command

/-- Visit the union of all transitive dependency sets once, including theorem bodies. -/
private def dependencies (env : Environment) (roots : Array Name) : IO (Std.HashSet Name) := do
  let mut todo := roots
  let mut seen : Std.HashSet Name := {}
  let mut base : Array Name := #[]
  let consts := env.checked.get.constants
  while !todo.isEmpty do
    let n := todo.back!
    todo := todo.pop
    if seen.contains n then continue
    seen := seen.insert n
    let some ci := consts.find? n | throw (IO.userError s!"Missing constant {n}")
    todo := todo ++ ci.type.getUsedConstants
    match ci with
    | .inductInfo v => todo := todo ++ v.ctors.toArray
    | .ctorInfo _ | .recInfo _ | .quotInfo _ => pure ()
    | _ =>
      if let some body := ci.value? true then
        todo := todo ++ body.getUsedConstants
      else
        unless #[`propext,`Classical.choice,`Quot.sound].contains n do
          throw (IO.userError s!"Unapproved dependency {n}")
        base := base.push n
  IO.println s!"Closure {seen.size} constants, assumptions {base.qsort Name.lt}"
  return seen

private def isGeneratedHelper (n : Name) : Bool :=
  match n with
  | .str _ s =>
    s.startsWith "eq_" || s.startsWith "_proof_" || s.startsWith "_simp_" ||
    s == "inj" || s == "else_eq" || s == "congr_simp" || s == "sizeOf_spec" || s == "ofNat_ctorIdx" || s == "brecOn" ||
    s == "injEq" || s.startsWith "noConfusion" || s == "casesOn" ||
    s == "below" || s == "ibelow" || s == "recOn"
  | _ => false

private def audit : MetaM Unit := do
  let env := (← getEnv).setExporting false
  let expected : Array Name := #[
    `RhoFloor.Track89.beta_comm,
    `RhoFloor.Track89.beta_radical,
    `RhoFloor.Track89.adjoint_iff,
    `RhoFloor.Track89.polar_scramble,
    `RhoFloor.Track89.scramble_adjoints,
    `RhoFloor.Track89.coeff_add,
    `RhoFloor.Track89.coeff_sum,
    `RhoFloor.Track89.coeff_surj,
    `RhoFloor.Track89.coeff_bit,
    `RhoFloor.Track89.coeff_independent,
    `RhoFloor.Track89.coeff_degree,
    `RhoFloor.Track89.coeff_constant,
    `RhoFloor.Track89.pc_sum,
    `RhoFloor.Track89.pc_multiply,
    `RhoFloor.Track89.binary_cancel,
    `RhoFloor.Track89.pc_clear,
    `RhoFloor.Track89.missing_column,
    `RhoFloor.Track89.product_swap,
    `RhoFloor.Track89.implies_zero,
    `RhoFloor.Track89.diagonal_zero,
    `RhoFloor.Track89.off_diagonal,
    `RhoFloor.Track89.all_one,
    `RhoFloor.Track89.sa_infeasible,
    `RhoFloor.Track89.small_degree,
    `RhoFloor.Track89.three_color,
    `RhoFloor.Track89.independent_strip,
    `RhoFloor.Track89.sign_sum,
    `RhoFloor.Track89.strip_zero,
    `RhoFloor.Track89.sum_indicators,
    `RhoFloor.Track89.wire_upper,
    `RhoFloor.Track89.binary_center,
    `RhoFloor.Track89.orientation,
    `RhoFloor.Track89.inner_inverse,
    `RhoFloor.Track89.corner_step,
    `RhoFloor.Track89.primitive_chart,
    `RhoFloor.Track89.cycle_avoid,
    `RhoFloor.Track89.reduced_xor,
    `RhoFloor.Track89.xor_identity,
    `RhoFloor.Track89.point_rows,
    `RhoFloor.Track89.cycle_missed,
    `RhoFloor.Track89.degree_normalize,
    `RhoFloor.Track89.dynamic_normal_form,
    `RhoFloor.Track89.pc_lower,
    `RhoFloor.Track89.pc_exact,
    `RhoFloor.Track89.atom_card,
    `RhoFloor.Track89.low_add,
    `RhoFloor.Track89.local_add,
    `RhoFloor.Track89.local_mono,
    `RhoFloor.Track89.d_apply,
    `RhoFloor.Track89.d_add,
    `RhoFloor.Track89.d_z,
    `RhoFloor.Track89.d_low,
    `RhoFloor.Track89.d_local,
    `RhoFloor.Track89.d_shift,
    `RhoFloor.Track89.d_square,
    `RhoFloor.Track89.zero_sound,
    `RhoFloor.Track89.ev_append,
    `RhoFloor.Track89.row_sound,
    `RhoFloor.Track89.dual_value,
    `RhoFloor.Track89.dual_positive,
    `RhoFloor.Track89.negative_3,
    `RhoFloor.Track89.refute_3,
    `RhoFloor.Track89.negative_4,
    `RhoFloor.Track89.refute_4,
    `RhoFloor.Track89.shift_raise,
    `RhoFloor.Track89.diff_noMark,
    `RhoFloor.Track89.square_zero_exact,
    `RhoFloor.Track89.forced_consistent,
    `RhoFloor.Track89.lifted_tree,
    `RhoFloor.Track89.changed_support,
    `RhoFloor.Track89.product_unchanged,
    `RhoFloor.Track89.changed_positive,
    `RhoFloor.Track89.hyperbola_extension,
    `RhoFloor.Track89.extract_low,
    `RhoFloor.Track89.pair_color,
    `RhoFloor.Track89.face_disjoint,
    `RhoFloor.Track89.extract_cycle,
    `RhoFloor.Track89.prescribed,
    `RhoFloor.Track89.same_block,
    `RhoFloor.Track89.lifted_parity,
    `RhoFloor.Track89.base_probability,
    `RhoFloor.Track89.order_triple,
    `RhoFloor.Track89.hyper_sa,
    `RhoFloor.Track89.bd_add,
    `RhoFloor.Track89.bd_square,
    `RhoFloor.Track89.transform_add,
    `RhoFloor.Track89.principal_symbol,
    `RhoFloor.Track89.bd_low,
    `RhoFloor.Track89.leading_cycle,
    `RhoFloor.Track89.filtered_drop,
    `RhoFloor.Track89.make_frame,
    `RhoFloor.Track89.sa_frames,
    `RhoFloor.Track89.gl_finite,
    `RhoFloor.Track89.frame_checks,
    `RhoFloor.Track89.frame_projection,
    `RhoFloor.Track89.chain_twice,
    `RhoFloor.Track89.shift_add,
    `RhoFloor.Track89.d_restrict,
    `RhoFloor.Track89.face_both,
    `RhoFloor.Track89.extend_face,
    `RhoFloor.Track89.local_join,
    `RhoFloor.Track89.weight_step,
    `RhoFloor.Track89.weight_exists,
    `RhoFloor.Track89.glue_faces,
    `RhoFloor.Track89.scale_ev,
    `RhoFloor.Track89.gram_positive,
    `RhoFloor.Track89.zDot_real,
    `RhoFloor.Track89.gram_rank,
    `RhoFloor.Track89.seed_normal,
    `RhoFloor.Track89.seed_pos,
    `RhoFloor.Track89.spin_unit,
    `RhoFloor.Track89.seed_factor,
    `RhoFloor.Track89.mask_fair,
    `RhoFloor.Track89.local_normal,
    `RhoFloor.Track89.local_consistent,
    `RhoFloor.Track89.local_lift,
    `RhoFloor.Track89.label_budget,
    `RhoFloor.Track89.sa_pair,
    `RhoFloor.Track89.sa_two_rows,
    `RhoFloor.Track89.sa_implication,
    `RhoFloor.Track89.sa_chain,
    `RhoFloor.Track89.sa_three,
    `RhoFloor.Track89.gram_sign,
    `RhoFloor.Track89.gram_force,
    `RhoFloor.Track89.mux_force,
    `RhoFloor.Track89.and_force,
    `RhoFloor.Track89.matched_link,
    `RhoFloor.Track89.matched_cycle,
    `RhoFloor.Track89.minor_degree,
    `RhoFloor.Track89.expand_minor,
    `RhoFloor.Track89.descent_identity,
    `RhoFloor.Track89.minor_descent,
    `RhoFloor.Track89.pc_upper,
    `RhoFloor.Track89.opposite_pairs,
    `RhoFloor.Track89.opposite_square,
    `RhoFloor.Track89.fixed_pairs,
    `RhoFloor.Track89.opposite_limit,
    `RhoFloor.Track89.no_homogeneous,
    `RhoFloor.Track89.fourier_budget,
    `RhoFloor.Track89.triple_probability,
    `RhoFloor.Track89.hyperbola_pivots,
    `RhoFloor.Track89.p5_quadratic,
    `RhoFloor.Track89.p5_refutation,
    `RhoFloor.Track89.product_affine,
    `RhoFloor.Track89.parity_affine,
    `RhoFloor.Track89.path_unique,
    `RhoFloor.Track89.initial_zero,
    `RhoFloor.Track89.product_literal,
    `RhoFloor.Track89.hyper_psd,
    `RhoFloor.Track89.hyper_pair,
    `RhoFloor.Track89.path_present,
    `RhoFloor.Track89.syndrome_eval,
    `RhoFloor.Track89.pin_equivalence,
    `RhoFloor.Track89.weight_transfer,
    `RhoFloor.Track89.twin_projective_weight,
    `RhoFloor.Track89.twin_hexagon,
    `RhoFloor.Track89.plane_witness,
    `RhoFloor.Track89.plane_minimum,
    `RhoFloor.Track89.projective_minimum,
    `RhoFloor.Track89.unit_probe,
    `RhoFloor.Track89.polar_lower,
    `RhoFloor.Track89.p5_rank,
    `RhoFloor.Track89.p5_separation,
    `RhoFloor.Track89.p5_odd,
    `RhoFloor.Track89.p5_family,
    `RhoFloor.Track89.grid_bounds,
    `RhoFloor.Track89.branch_bounds,
    `RhoFloor.Track89.directional_prices,
    `RhoFloor.Track89.equal_loss,
    `RhoFloor.Track89.price_budget,
    `RhoFloor.Track89.uv_rank,
    `RhoFloor.Track89.dependent_rows,
    `RhoFloor.Track89.block_lower,
    `RhoFloor.Track89.erase_block,
    `RhoFloor.Track89.disjoint_design,
    `RhoFloor.Track89.floor_design,
    `RhoFloor.Track89.universal_hit,
    `RhoFloor.Track89.rank_one_ceiling,
    `RhoFloor.Track89.identity_errors,
    `RhoFloor.Track89.oriented_product,
    `RhoFloor.Track89.reject_linear,
    `RhoFloor.Track89.recognize,
    `RhoFloor.Track89.recover_word,
    `RhoFloor.Track89.recovered_basis,
    `RhoFloor.Track89.deterministic_recovery,
    `RhoFloor.Track89.rectangle_gram,
    `RhoFloor.Track89.rectangle_lifts,
    `RhoFloor.Track89.rectangle_obstruction,
    `RhoFloor.Track89.relabel_or,
    `RhoFloor.Track89.relabel_pow,
    `RhoFloor.Track89.move_bound,
    `RhoFloor.Track89.tag_move,
    `RhoFloor.Track89.restrict_four,
    `RhoFloor.Track89.refute_larger,
    `RhoFloor.Track89.update_eval,
    `RhoFloor.Track89.update_pos,
    `RhoFloor.Track89.signing_step,
    `RhoFloor.Track89.price_signing,
    `RhoFloor.Track89.price_avoid,
    `RhoFloor.Track89.signed_avoid,
    `RhoFloor.Track89.mixed_avoid,
    `RhoFloor.Track89.six_inputs,
    `RhoFloor.Track89.simplex_pair,
    `RhoFloor.Track89.simplex_feasible,
    `RhoFloor.Track89.simplex_rank,
    `RhoFloor.Track89.no_rank_only,
    `RhoFloor.Track89.average_nonneg,
    `RhoFloor.Track89.tensor_split,
    `RhoFloor.Track89.tensor_one,
    `RhoFloor.Track89.tensor_eval,
    `RhoFloor.Track89.tensor_zero,
    `RhoFloor.Track89.probability_budget,
    `RhoFloor.Track89.affine_psd,
    `RhoFloor.Track89.move_vector,
    `RhoFloor.Track89.match_frame,
    `RhoFloor.Track89.paired_frames,
    `RhoFloor.Track89.gray_flag,
    `RhoFloor.Track89.positive_flag,
    `RhoFloor.Track89.color_dot,
    `RhoFloor.Track89.twin_four]
  let definitions : Array Name := #[
    `RhoFloor.Track89.Rect,
    `RhoFloor.Track89.Input,
    `RhoFloor.Track89.beta,
    `RhoFloor.Track89.Adjoints,
    `RhoFloor.Track89.polar,
    `RhoFloor.Track89.scrambled,
    `RhoFloor.Track89.coefficient,
    `RhoFloor.Track89.point,
    `RhoFloor.Track89.evalBits,
    `RhoFloor.Track89.Polynomial,
    `RhoFloor.Track89.Slots,
    `RhoFloor.Track89.leftVars,
    `RhoFloor.Track89.rightVars,
    `RhoFloor.Track89.uvSystem,
    `RhoFloor.Track89.productTests,
    `RhoFloor.Track89.incident,
    `RhoFloor.Track89.signBit,
    `RhoFloor.Track89.budget,
    `RhoFloor.Track89.indicator,
    `RhoFloor.Track89.prefixSpin,
    `RhoFloor.Track89.fixedBits,
    `RhoFloor.Track89.cycleSign,
    `RhoFloor.Track89.cycleTarget,
    `RhoFloor.Track89.spinBool,
    `RhoFloor.Track89.matchedValue,
    `RhoFloor.Track89.pointGram,
    `RhoFloor.Track89.represents,
    `RhoFloor.Track89.Label,
    `RhoFloor.Track89.Mono,
    `RhoFloor.Track89.Marks,
    `RhoFloor.Track89.Chain,
    `RhoFloor.Track89.mark,
    `RhoFloor.Track89.color,
    `RhoFloor.Track89.atomPair,
    `RhoFloor.Track89.low,
    `RhoFloor.Track89.fits,
    `RhoFloor.Track89.localZero,
    `RhoFloor.Track89.shift,
    `RhoFloor.Track89.squareStep,
    `RhoFloor.Track89.diff,
    `RhoFloor.Track89.Terms,
    `RhoFloor.Track89.Root,
    `RhoFloor.Track89.Lift,
    `RhoFloor.Track89.ev,
    `RhoFloor.Track89.sweep,
    `RhoFloor.Track89.bucket,
    `RhoFloor.Track89.zeroCheck,
    `RhoFloor.Track89.tag,
    `RhoFloor.Track89.squareTerms,
    `RhoFloor.Track89.gateRow,
    `RhoFloor.Track89.rowTerms,
    `RhoFloor.Track89.rowOK,
    `RhoFloor.Track89.rootOK,
    `RhoFloor.Track89.wireRows,
    `RhoFloor.Track89.wirePSD,
    `RhoFloor.Track89.roots3,
    `RhoFloor.Track89.lifts3,
    `RhoFloor.Track89.roots4,
    `RhoFloor.Track89.lifts4,
    `RhoFloor.Track89.raiseMark,
    `RhoFloor.Track89.noMark,
    `RhoFloor.Track89.forced,
    `RhoFloor.Track89.extended,
    `RhoFloor.Track89.fourierThree,
    `RhoFloor.Track89.extractPair,
    `RhoFloor.Track89.corrected,
    `RhoFloor.Track89.probThree,
    `RhoFloor.Track89.bitRow,
    `RhoFloor.Track89.transformed,
    `RhoFloor.Track89.bd,
    `RhoFloor.Track89.leading,
    `RhoFloor.Track89.Ambient,
    `RhoFloor.Track89.Changes,
    `RhoFloor.Track89.frameLaw,
    `RhoFloor.Track89.cycleExact,
    `RhoFloor.Track89.projectColors,
    `RhoFloor.Track89.weightJ,
    `RhoFloor.Track89.integerEv,
    `RhoFloor.Track89.score,
    `RhoFloor.Track89.zDot,
    `RhoFloor.Track89.Slot,
    `RhoFloor.Track89.Address,
    `RhoFloor.Track89.Wire,
    `RhoFloor.Track89.Seed,
    `RhoFloor.Track89.coin,
    `RhoFloor.Track89.seedWeight,
    `RhoFloor.Track89.privateIndex,
    `RhoFloor.Track89.isMask,
    `RhoFloor.Track89.spinValue,
    `RhoFloor.Track89.localFrame,
    `RhoFloor.Track89.localAverage,
    `RhoFloor.Track89.includeLabels,
    `RhoFloor.Track89.pairLaw,
    `RhoFloor.Track89.singleMean,
    `RhoFloor.Track89.couple,
    `RhoFloor.Track89.singleSpin,
    `RhoFloor.Track89.twoSpin,
    `RhoFloor.Track89.muxRows,
    `RhoFloor.Track89.andRows,
    `RhoFloor.Track89.matchedRows,
    `RhoFloor.Track89.uvMinor,
    `RhoFloor.Track89.prepend,
    `RhoFloor.Track89.newColumn,
    `RhoFloor.Track89.rowForm,
    `RhoFloor.Track89.crossSpin,
    `RhoFloor.Track89.rowSquare,
    `RhoFloor.Track89.p5Equation,
    `RhoFloor.Track89.oddSystem,
    `RhoFloor.Track89.onGate,
    `RhoFloor.Track89.pathSign,
    `RhoFloor.Track89.pathGate,
    `RhoFloor.Track89.Draw,
    `RhoFloor.Track89.spinAt,
    `RhoFloor.Track89.initialThree,
    `RhoFloor.Track89.hyperLaw,
    `RhoFloor.Track89.TwinWord,
    `RhoFloor.Track89.syndrome,
    `RhoFloor.Track89.targetBit,
    `RhoFloor.Track89.fullTwinHit,
    `RhoFloor.Track89.twinWeights,
    `RhoFloor.Track89.missedWeights,
    `RhoFloor.Track89.probeU,
    `RhoFloor.Track89.probeV,
    `RhoFloor.Track89.polarTable,
    `RhoFloor.Track89.goldreich,
    `RhoFloor.Track89.pinPrice,
    `RhoFloor.Track89.tailPrice,
    `RhoFloor.Track89.optimum,
    `RhoFloor.Track89.grid,
    `RhoFloor.Track89.Bit,
    `RhoFloor.Track89.rowErrors,
    `RhoFloor.Track89.rowHit,
    `RhoFloor.Track89.oriented,
    `RhoFloor.Track89.leftSide,
    `RhoFloor.Track89.verified,
    `RhoFloor.Track89.chartWords,
    `RhoFloor.Track89.targetSign,
    `RhoFloor.Track89.special,
    `RhoFloor.Track89.tripleMoment,
    `RhoFloor.Track89.quadraticRows,
    `RhoFloor.Track89.rectRows,
    `RhoFloor.Track89.rectGram,
    `RhoFloor.Track89.direction,
    `RhoFloor.Track89.relabel,
    `RhoFloor.Track89.embedFour,
    `RhoFloor.Track89.moveFour,
    `RhoFloor.Track89.updateForm,
    `RhoFloor.Track89.denom,
    `RhoFloor.Track89.gateCost,
    `RhoFloor.Track89.signedGate,
    `RhoFloor.Track89.simplex,
    `RhoFloor.Track89.simplexLeft,
    `RhoFloor.Track89.simplexWeight,
    `RhoFloor.Track89.maskHead,
    `RhoFloor.Track89.rawThree,
    `RhoFloor.Track89.momentsThree,
    `RhoFloor.Track89.passesTwo,
    `RhoFloor.Track89.average,
    `RhoFloor.Track89.tensor,
    `RhoFloor.Track89.noFour,
    `RhoFloor.Track89.activeL,
    `RhoFloor.Track89.activeR,
    `RhoFloor.Track89.gray,
    `RhoFloor.Track89.flagL,
    `RhoFloor.Track89.flagR,
    `RhoFloor.Track89.TwinColor,
    `RhoFloor.Track89.encodeL,
    `RhoFloor.Track89.encodeR,
    `RhoFloor.Track89.dotTwo,
    `RhoFloor.Track89.twinHit]
  let mut names := #[]
  let mut sourceCompThms := #[]
  let mut umbrellaSourceThms := #[]
  let mut genHelpers := #[]
  let mut hidden : Nat := 0
  let mut count : Nat := 0
  for m in env.header.moduleNames do
    unless m.toString.startsWith "RhoFloor.Frontier.Track89" do continue
    let some idx := env.getModuleIdx? m | throwError "Missing {m}"
    let dt := env.header.moduleData[idx.toNat]!
    unless dt.constNames.size == dt.constants.size && !dt.constNames.isEmpty do
      throwError "Incomplete module {m}"
    for i in [:dt.constNames.size] do
      let n := dt.constNames[i]!
      let ci := dt.constants[i]!
      if !isPrivateName n && ci.isTheorem then
        if (env.getProjectionFnInfo? n).isSome then
          genHelpers := genHelpers.push n
        else if (Lean.declRangeExt.find? env n).isSome then
          if m == `RhoFloor.Frontier.Track89 then
            umbrellaSourceThms := umbrellaSourceThms.push n
          else
            sourceCompThms := sourceCompThms.push n
        else
          unless isGeneratedHelper n do
            throwError "Unclassified range-less public theorem {n}"
          genHelpers := genHelpers.push n
    let priv := (dt.constNames.filter isPrivateName).size
    let total := dt.constNames.size
    names := names ++ dt.constNames
    count := count+1
    hidden := hidden+priv
    IO.println s!"{m} {total-priv} public {priv} private {total} total"
  unless count == 44 do throwError "Module count mismatch"
  let capstoneName := `RhoFloor.Track89.track89_master_capstone
  unless umbrellaSourceThms == #[capstoneName] do
    throwError "Unexpected umbrella public source theorems {umbrellaSourceThms}"
  let mut expectedSet : Std.HashSet Name := {}
  for n in expected do
    if expectedSet.contains n then throwError "Duplicate roster entry {n}"
    expectedSet := expectedSet.insert n
  let mut sourceSet : Std.HashSet Name := {}
  for n in sourceCompThms do
    sourceSet := sourceSet.insert n
    unless expectedSet.contains n do
      throwError "Uncovered public source theorem {n}"
  for n in expected do
    unless sourceSet.contains n do
      throwError "Roster entry missing from public source theorems {n}"
  unless sourceCompThms.size == expected.size do
    throwError "Source theorem count mismatch"
  let distinct := names.foldl (fun (out : Std.HashSet Name) n => out.insert n) {}
  unless distinct.size ≤ names.size do throwError "Bad name count"
  IO.println s!"PASS {count} modules {names.size} entries {distinct.size} distinct names {names.size-hidden} public {hidden} private"
  IO.println s!"PASS completeness {sourceCompThms.size} component source theorems + {umbrellaSourceThms.size} capstone = {sourceCompThms.size + umbrellaSourceThms.size}, {genHelpers.size} generated helpers"
  let _ ← dependencies env names
  let reached ← dependencies env #[capstoneName]
  let mut checkedDefs : Std.HashSet Name := {}
  for n in definitions do
    unless distinct.contains n && !checkedDefs.contains n do throwError "Unknown or duplicate {n}"
    unless (Lean.declRangeExt.find? env n).isSome do throwError "Missing definition range {n}"
    unless (← getConstInfo n).isDefinition do throwError "Expected definition {n}"
    unless reached.contains n do throwError "Unreachable definition {n}"
    checkedDefs := checkedDefs.insert n
  IO.println s!"PASS capstone reaches {checkedDefs.size}/{definitions.size} source definitions and abbreviations"
  do
    let cap ← getConstInfo capstoneName
    let some body := cap.value? true | throwError "Missing proof body"
    let mut ty := cap.type
    let mut pf := body
    for i in [:expected.size] do
      let n := expected[i]!
      unless names.contains n && (← getConstInfo n).isTheorem do throwError "Unexpected {n}"
      let mut actual := ty
      let mut witness := pf
      if i+1 < expected.size then
        unless ty.isAppOfArity ``And 2 && pf.isAppOfArity ``And.intro 4 do
          throwError "Malformed conjunction at {i}"
        actual := ty.appFn!.appArg!
        witness := pf.appFn!.appArg!
        ty := ty.appArg!
        pf := pf.appArg!
      let wanted ← inferType (← mkConstWithFreshMVarLevels n)
      unless ← isDefEq actual wanted do throwError "Type mismatch for {n}"
      unless witness.isConstOf n do throwError "Wrong proof for {n}"
    IO.println s!"PASS isDefEq and proof constants {expected.size}/{expected.size}"

def main : IO Unit := do
  Lean.initSearchPath (← Lean.findSysroot)
  let mut imports := #[]
  for entry in ← System.FilePath.readDir "RhoFloor/Frontier" do
    if entry.fileName.startsWith "Track89" && entry.fileName.endsWith ".lean" then
      let mod := Name.str `RhoFloor.Frontier (entry.fileName.dropEnd 5).toString
      imports := imports.push ({ module := mod, importAll := true } : Lean.Import)
  let env ← Lean.importModules (imports.qsort fun a b => Name.lt a.module b.module) {} (trustLevel := 0) (level := .private)
  let _ ← audit.toIO { fileName := "Audit.lean", fileMap := default } { env := env }

-- Check the local kernel graph separately from the imported Track 89 modules.
run_cmd do
  let env := (← getEnv).setExporting false
  let locals := env.checked.get.constants.map₂
  let mut todo := #[`main]
  let mut seen : Std.HashSet Name := {}
  while !todo.isEmpty do
    let n := todo.back!
    todo := todo.pop
    if seen.contains n then continue
    let some ci := locals.find? n | continue
    seen := seen.insert n
    for dep in ci.getUsedConstantsAsSet do
      todo := todo.push dep
  unless seen.contains `main do throwError "Missing audit entry point"
  for (n, ci) in locals do
    if ci.isDefinition && !seen.contains n then
      throwError "Unreachable audit definition {n}"
  -- The initial reference is just the keyword. Parse the full command before
  -- checking its tail with Lean's whitespace and nested comment scanner.
  let source := (← getFileMap).source
  let some start := (← getRef).getPos? | throwError "Missing command position"
  let input := Parser.mkInputContext source (← getFileName)
  let ctx : Parser.ParserModuleContext := { env, options := ← getOptions }
  let (cmd, _, msgs) := Parser.parseCommand input ctx { pos := start } {}
  if msgs.hasErrors then throwError "Cannot parse final audit command"
  withRef cmd do
    let some tail := (← getRef).getTailPos? | throwError "Missing command end"
    let rest := Parser.whitespace.run input ctx (Parser.getTokenTable env) ((Parser.mkParserState source).setPos tail)
    unless rest.allErrors.isEmpty && input.atEnd rest.pos do
      throwError "Trailing code after final audit command"
