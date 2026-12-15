import Lean

open Lean Meta Elab Command

/-- Visit the union of all transitive dependency sets once, including theorem bodies. -/
private def dependencies (env : Environment) (roots : Array Name) : IO Unit := do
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
    | .defnInfo v => todo := todo ++ v.value.getUsedConstants
    | .thmInfo v => todo := todo ++ v.value.getUsedConstants
    | .opaqueInfo v => todo := todo ++ v.value.getUsedConstants
    | .inductInfo v => todo := todo ++ v.ctors.toArray
    | .ctorInfo _ | .recInfo _ | .quotInfo _ => pure ()
    | _ =>
      unless #[`propext,`Classical.choice,`Quot.sound].contains n do
        throw (IO.userError s!"Unapproved dependency {n}")
      base := base.push n
  IO.println s!"Closure {seen.size} constants, assumptions {base.qsort Name.lt}"

private def isGeneratedHelper (n : Name) : Bool :=
  match n with
  | .str _ s =>
    s == "congr_simp" || s.startsWith "eq_" || s.startsWith "_proof_" || s.startsWith "_simp_" ||
    s == "sizeOf_spec" || s == "ofNat_ctorIdx" || s == "brecOn" ||
    s == "injEq" || s.startsWith "noConfusion" || s == "casesOn" ||
    s == "below" || s == "ibelow" || s == "recOn"
  | _ => false

private def audit : MetaM Unit := do
  let env := (← getEnv).setExporting false
  let expected : Array Name := #[
    `RhoFloor.Track84.balanced_split,
    `RhoFloor.Track84.bounded_section,
    `RhoFloor.Track84.bounded_cleanup,
    `RhoFloor.Track84.repeated,
    `RhoFloor.Track84.copies_cost,
    `RhoFloor.Track84.copies_section,
    `RhoFloor.Track84.route,
    `RhoFloor.Track84.flat_tensor,
    `RhoFloor.Track84.bias_floor,
    `RhoFloor.Track84.bias_ceiling,
    `RhoFloor.Track84.analytic_rank,
    `RhoFloor.Track84.affine_RM,
    `RhoFloor.Track84.program_circuit,
    `RhoFloor.Track84.product_cost,
    `RhoFloor.Track84.breaker_cost,
    `RhoFloor.Track84.breaker_reset,
    `RhoFloor.Track84.breaker_varies,
    `RhoFloor.Track84.breaker_pin,
    `RhoFloor.Track84.breaker_inverse,
    `RhoFloor.Track84.broken_lower,
    `RhoFloor.Track84.broken_bounds,
    `RhoFloor.Track84.dirty_lower,
    `RhoFloor.Track84.dirty_optimum,
    `RhoFloor.Track84.saved_affine,
    `RhoFloor.Track84.singleton_bound,
    `RhoFloor.Track84.code_ceiling,
    `RhoFloor.Track84.exterior_ceiling,
    `RhoFloor.Track84.forced_code_ceiling,
    `RhoFloor.Track84.polar_bias,
    `RhoFloor.Track84.symplectic_ceiling,
    `RhoFloor.Track84.full_turn,
    `RhoFloor.Track84.rotate_chi,
    `RhoFloor.Track84.chi_equation,
    `RhoFloor.Track84.scan_chi,
    `RhoFloor.Track84.row_cost,
    `RhoFloor.Track84.segment_next,
    `RhoFloor.Track84.segment_card,
    `RhoFloor.Track84.segment_inj,
    `RhoFloor.Track84.trail_back,
    `RhoFloor.Track84.trail_top,
    `RhoFloor.Track84.top_indicator,
    `RhoFloor.Track84.extend_dim,
    `RhoFloor.Track84.split_bank,
    `RhoFloor.Track84.saved_move,
    `RhoFloor.Track84.shuffle_span,
    `RhoFloor.Track84.shuffle_cost,
    `RhoFloor.Track84.one_bit_cliff,
    `RhoFloor.Track84.cube_block,
    `RhoFloor.Track84.block_bias,
    `RhoFloor.Track84.track61_code_wall,
    `RhoFloor.Track84.core_width,
    `RhoFloor.Track84.factor_extract,
    `RhoFloor.Track84.factor_cost,
    `RhoFloor.Track84.factor_degree,
    `RhoFloor.Track84.universal_core,
    `RhoFloor.Track84.bijective_core,
    `RhoFloor.Track84.chain,
    `RhoFloor.Track84.pad,
    `RhoFloor.Track84.series,
    `RhoFloor.Track84.batch,
    `RhoFloor.Track84.products,
    `RhoFloor.Track84.precompose,
    `RhoFloor.Track84.subst_aff,
    `RhoFloor.Track84.restrict_power,
    `RhoFloor.Track84.detector,
    `RhoFloor.Track84.rectangles,
    `RhoFloor.Track84.cycle_forward,
    `RhoFloor.Track84.pin_aff,
    `RhoFloor.Track84.cyclic_exact,
    `RhoFloor.Track84.minors_iff,
    `RhoFloor.Track84.masked_injective,
    `RhoFloor.Track84.masked_inverse,
    `RhoFloor.Track84.dag_characterization,
    `RhoFloor.Track84.routed_parity,
    `RhoFloor.Track84.routed_product,
    `RhoFloor.Track84.parity_upper,
    `RhoFloor.Track84.hole_sum,
    `RhoFloor.Track84.vertex_forced,
    `RhoFloor.Track84.third_low,
    `RhoFloor.Track84.inv4_correct,
    `RhoFloor.Track84.inv4_rank,
    `RhoFloor.Track84.inv4_cost,
    `RhoFloor.Track84.inv4_pair,
    `RhoFloor.Track84.aux_span,
    `RhoFloor.Track84.aux_start,
    `RhoFloor.Track84.dirty_compile,
    `RhoFloor.Track84.cost_subst,
    `RhoFloor.Track84.dirty_trade,
    `RhoFloor.Track84.order_three,
    `RhoFloor.Track84.uniform_three,
    `RhoFloor.Track84.flat_same,
    `RhoFloor.Track84.observable_bound,
    `RhoFloor.Track84.stitch,
    `RhoFloor.Track84.lift_aff,
    `RhoFloor.Track84.lift_code,
    `RhoFloor.Track84.glue_core,
    `RhoFloor.Track84.gold_derivative,
    `RhoFloor.Track84.gold_quadratic,
    `RhoFloor.Track84.gold_kernel,
    `RhoFloor.Track84.gold_bias,
    `RhoFloor.Track84.gold_bounds,
    `RhoFloor.Track84.complement_exp,
    `RhoFloor.Track84.inv_high,
    `RhoFloor.Track84.gold_inverse_lower,
    `RhoFloor.Track84.row_low,
    `RhoFloor.Track84.row_identity,
    `RhoFloor.Track84.row_exact,
    `RhoFloor.Track84.chi_exact,
    `RhoFloor.Track84.odd_keccak,
    `RhoFloor.Track84.parity_many_forward,
    `RhoFloor.Track84.test_square,
    `RhoFloor.Track84.test_lane,
    `RhoFloor.Track84.parity_many_lower,
    `RhoFloor.Track84.parity_many_exact,
    `RhoFloor.Track84.mask_drop,
    `RhoFloor.Track84.mask_ceiling,
    `RhoFloor.Track84.split_trace,
    `RhoFloor.Track84.trace_degree,
    `RhoFloor.Track84.trace_separates,
    `RhoFloor.Track84.four_lower,
    `RhoFloor.Track84.four_dirty,
    `RhoFloor.Track84.four_clean,
    `RhoFloor.Track84.duo_cost,
    `RhoFloor.Track84.duo_exact,
    `RhoFloor.Track84.chi5_pair,
    `RhoFloor.Track84.cyclic_pair,
    `RhoFloor.Track84.lane_sum,
    `RhoFloor.Track84.agree_sum,
    `RhoFloor.Track84.restore_lane,
    `RhoFloor.Track84.lane_input,
    `RhoFloor.Track84.parity_forward,
    `RhoFloor.Track84.charge_mem,
    `RhoFloor.Track84.supplied,
    `RhoFloor.Track84.charge_at,
    `RhoFloor.Track84.routes_exist,
    `RhoFloor.Track84.affine_three,
    `RhoFloor.Track84.pieces,
    `RhoFloor.Track84.large_piece,
    `RhoFloor.Track84.select_hit,
    `RhoFloor.Track84.select_cost,
    `RhoFloor.Track84.polar_diagonal,
    `RhoFloor.Track84.flag_zero,
    `RhoFloor.Track84.pivot_live,
    `RhoFloor.Track84.pivot_dead,
    `RhoFloor.Track84.exp_arith,
    `RhoFloor.Track84.exp_inverse,
    `RhoFloor.Track84.tr_outputs,
    `RhoFloor.Track84.tr_step,
    `RhoFloor.Track84.tr_pow_step,
    `RhoFloor.Track84.tr_inv_degree,
    `RhoFloor.Track84.plain_base,
    `RhoFloor.Track84.one_low,
    `RhoFloor.Track84.add_low,
    `RhoFloor.Track84.two_low,
    `RhoFloor.Track84.separated_prefix,
    `RhoFloor.Track84.test_image,
    `RhoFloor.Track84.forced_quartic,
    `RhoFloor.Track84.no_cubic_section,
    `RhoFloor.Track84.increment,
    `RhoFloor.Track84.rank_witness,
    `RhoFloor.Track84.constant_aff,
    `RhoFloor.Track84.pure_left,
    `RhoFloor.Track84.pure_right,
    `RhoFloor.Track84.duo_lower,
    `RhoFloor.Track84.sl2_table,
    `RhoFloor.Track84.sl2_invariance,
    `RhoFloor.Track84.flipped,
    `RhoFloor.Track84.quadratic_low,
    `RhoFloor.Track84.gate_low,
    `RhoFloor.Track84.flip_factor,
    `RhoFloor.Track84.second_low,
    `RhoFloor.Track84.relabel_cost,
    `RhoFloor.Track84.cliff_family,
    `RhoFloor.Track84.cliff64,
    `RhoFloor.Track84.cliff_limit,
    `RhoFloor.Track84.uniform_batch_limit,
    `RhoFloor.Track84.scan_cost,
    `RhoFloor.Track84.scan_correct,
    `RhoFloor.Track84.cycle_cost,
    `RhoFloor.Track84.twoPass_left,
    `RhoFloor.Track84.twoPass_section,
    `RhoFloor.Track84.pivot_identity,
    `RhoFloor.Track84.polar_shift,
    `RhoFloor.Track84.recovery_correct,
    `RhoFloor.Track84.pivot_program,
    `RhoFloor.Track84.universal_search,
    `RhoFloor.Track84.flip_regular,
    `RhoFloor.Track84.slice_aff,
    `RhoFloor.Track84.difference_aff,
    `RhoFloor.Track84.affine_criterion,
    `RhoFloor.Track84.quadratic_unmixed,
    `RhoFloor.Track84.marks_size,
    `RhoFloor.Track84.prev_mark,
    `RhoFloor.Track84.dist_after,
    `RhoFloor.Track84.dist_between,
    `RhoFloor.Track84.exposed_size,
    `RhoFloor.Track84.operand_space,
    `RhoFloor.Track84.relative_complement,
    `RhoFloor.Track84.retract_sum,
    `RhoFloor.Track84.evaluate_aff,
    `RhoFloor.Track84.encode_same,
    `RhoFloor.Track84.full_code,
    `RhoFloor.Track84.split_synthesis,
    `RhoFloor.Track84.section_synthesis,
    `RhoFloor.Track84.triangle_size,
    `RhoFloor.Track84.inner_point,
    `RhoFloor.Track84.inner_origin,
    `RhoFloor.Track84.inner_add,
    `RhoFloor.Track84.polar_expand,
    `RhoFloor.Track84.symmetric_sum,
    `RhoFloor.Track84.universal_upper,
    `RhoFloor.Track84.read_at,
    `RhoFloor.Track84.read_triangle,
    `RhoFloor.Track84.universal_exact,
    `RhoFloor.Track84.dist_zero,
    `RhoFloor.Track84.dist_inj,
    `RhoFloor.Track84.dist_next,
    `RhoFloor.Track84.cycle_solve,
    `RhoFloor.Track84.forced_eq,
    `RhoFloor.Track84.cycle_witness,
    `RhoFloor.Track84.cycle_lower]
  let mut names := #[]
  let mut distinctNames : Std.HashSet Name := {}
  let mut sourceDefs := #[]
  let mut sourceCompThms := #[]
  let mut umbrellaSourceThms := #[]
  let mut genHelpers := #[]
  let mut hidden : Nat := 0
  let mut count : Nat := 0
  for m in env.header.moduleNames do
    unless m.toString.startsWith "RhoFloor.Frontier.Track84" do continue
    let some idx := env.getModuleIdx? m | throwError "Missing {m}"
    let dt := env.header.moduleData[idx.toNat]!
    unless dt.constNames.size == dt.constants.size && !dt.constNames.isEmpty do
      throwError "Incomplete module {m}"
    for i in [:dt.constNames.size] do
      let n := dt.constNames[i]!
      let ci := dt.constants[i]!
      distinctNames := distinctNames.insert n
      if (Lean.declRangeExt.find? env n).isSome then
        match ci with
        | .defnInfo _ => sourceDefs := sourceDefs.push n
        | _ => pure ()
      if !isPrivateName n && ci.isTheorem then
        if (env.getProjectionFnInfo? n).isSome then
          genHelpers := genHelpers.push n
        else if (Lean.declRangeExt.find? env n).isSome then
          if m == `RhoFloor.Frontier.Track84 then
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
  unless count == 43 do throwError "Module count mismatch"
  let capstoneName := `RhoFloor.Track84.track84_master_capstone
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
  -- Verify every source definition/abbreviation is transitively reached from the capstone in the kernel.
  let consts := env.checked.get.constants
  let mut reachTodo := #[capstoneName]
  let mut reached : Std.HashSet Name := {}
  while !reachTodo.isEmpty do
    let n := reachTodo.back!
    reachTodo := reachTodo.pop
    if reached.contains n then continue
    reached := reached.insert n
    let some ci := consts.find? n | continue
    reachTodo := reachTodo ++ ci.type.getUsedConstants
    match ci with
    | .defnInfo v => reachTodo := reachTodo ++ v.value.getUsedConstants
    | .thmInfo v => reachTodo := reachTodo ++ v.value.getUsedConstants
    | .opaqueInfo v => reachTodo := reachTodo ++ v.value.getUsedConstants
    | .inductInfo v => reachTodo := reachTodo ++ v.ctors.toArray
    | _ => pure ()
  let mut deadDefs := #[]
  for n in sourceDefs do
    unless reached.contains n do
      deadDefs := deadDefs.push n
  unless deadDefs.isEmpty do
    throwError "Unreached source definitions {deadDefs}"
  IO.println s!"PASS {count} modules {names.size} module entries ({distinctNames.size} distinct kernel names) {names.size-hidden} public {hidden} private"
  IO.println s!"PASS completeness {sourceCompThms.size} component source theorems + {umbrellaSourceThms.size} capstone = {sourceCompThms.size + umbrellaSourceThms.size}, {genHelpers.size} generated helpers"
  IO.println s!"PASS kernel reachability {sourceDefs.size}/{sourceDefs.size} source definitions reached from capstone"
  dependencies env names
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
    if entry.fileName.startsWith "Track84" && entry.fileName.endsWith ".lean" then
      let mod := Name.str `RhoFloor.Frontier (entry.fileName.dropEnd 5).toString
      imports := imports.push ({ module := mod, importAll := true } : Lean.Import)
  let env ← Lean.importModules imports {} (trustLevel := 0) (level := .private)
  let _ ← audit.toIO { fileName := "Audit.lean", fileMap := default } { env := env }
