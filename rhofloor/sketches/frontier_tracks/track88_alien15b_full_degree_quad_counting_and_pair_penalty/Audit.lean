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
    | .defnInfo v => todo := todo ++ v.value.getUsedConstants
    | .thmInfo v => todo := todo ++ v.value.getUsedConstants
    | .opaqueInfo v => todo := todo ++ v.value.getUsedConstants
    | .inductInfo v => todo := todo ++ v.ctors.toArray
    | .recInfo v =>
      for rule in v.rules do
        todo := (todo.push rule.ctor) ++ rule.rhs.getUsedConstants
    | .ctorInfo _ | .quotInfo _ => pure ()
    | _ =>
      unless #[`propext,`Classical.choice,`Quot.sound].contains n do
        throw (IO.userError s!"Unapproved dependency {n}")
      base := base.push n
  IO.println s!"Closure {seen.size} constants, assumptions {base.qsort Name.lt}"
  return seen

private def isGeneratedHelper (n : Name) : Bool :=
  match n with
  | .str _ s =>
    s.startsWith "eq_" || s.startsWith "_proof_" || s.startsWith "_simp_" ||
    s == "sizeOf_spec" || s == "ofNat_ctorIdx" || s == "brecOn" ||
    s == "injEq" || s.startsWith "noConfusion" || s == "casesOn" ||
    s == "below" || s == "ibelow" || s == "recOn"
  | _ => false

private def audit : MetaM Unit := do
  let env := (← getEnv).setExporting false
  let expected : Array Name := #[
    `RhoFloor.Track88.evaluation_injective,
    `RhoFloor.Track88.synthesis_injective,
    `RhoFloor.Track88.ball_dimension,
    `RhoFloor.Track88.quadratic_dimension,
    `RhoFloor.Track88.phase_norms,
    `RhoFloor.Track88.pair_singleton,
    `RhoFloor.Track88.majority_singleton,
    `RhoFloor.Track88.phase_singleton,
    `RhoFloor.Track88.cancel_singleton,
    `RhoFloor.Track88.adjust_bound,
    `RhoFloor.Track88.dense_count,
    `RhoFloor.Track88.point_dense,
    `RhoFloor.Track88.parity_extreme,
    `RhoFloor.Track88.join_events,
    `RhoFloor.Track88.hybrid_average,
    `RhoFloor.Track88.rank_error,
    `RhoFloor.Track88.rs_layers,
    `RhoFloor.Track88.linear_test_union,
    `RhoFloor.Track88.grid_bag,
    `RhoFloor.Track88.copy_limits,
    `RhoFloor.Track88.mixed_symm,
    `RhoFloor.Track88.basis_cut,
    `RhoFloor.Track88.product_affine,
    `RhoFloor.Track88.coset_count,
    `RhoFloor.Track88.cube_sum,
    `RhoFloor.Track88.parity_zero,
    `RhoFloor.Track88.top_degree,
    `RhoFloor.Track88.degree_cap,
    `RhoFloor.Track88.width_upper,
    `RhoFloor.Track88.pair_route,
    `RhoFloor.Track88.width_tight,
    `RhoFloor.Track88.enumeration_boundary,
    `RhoFloor.Track88.chain_costs,
    `RhoFloor.Track88.disjoint_patterns,
    `RhoFloor.Track88.sketch_floor,
    `RhoFloor.Track88.doubled_clauses,
    `RhoFloor.Track88.disjoint_odd,
    `RhoFloor.Track88.disjoint_optimal,
    `RhoFloor.Track88.or_three_not_mq,
    `RhoFloor.Track88.point_mq,
    `RhoFloor.Track88.dyadic_cutoff,
    `RhoFloor.Track88.fallback,
    `RhoFloor.Track88.block_guarantee,
    `RhoFloor.Track88.pair_phase,
    `RhoFloor.Track88.merge_blocks,
    `RhoFloor.Track88.volume_quarter,
    `RhoFloor.Track88.frame_ratio,
    `RhoFloor.Track88.recover_direction,
    `RhoFloor.Track88.basis_injection,
    `RhoFloor.Track88.direction_bound,
    `RhoFloor.Track88.homogeneous_degree,
    `RhoFloor.Track88.recover_pair,
    `RhoFloor.Track88.graph_injection,
    `RhoFloor.Track88.graph_count,
    `RhoFloor.Track88.graph_growth,
    `RhoFloor.Track88.score_walsh,
    `RhoFloor.Track88.dense_powering,
    `RhoFloor.Track88.coeff_step,
    `RhoFloor.Track88.join_inversion,
    `RhoFloor.Track88.join_norm,
    `RhoFloor.Track88.hybrid_error,
    `RhoFloor.Track88.three_joins,
    `RhoFloor.Track88.eliminate_gate,
    `RhoFloor.Track88.chain_degree,
    `RhoFloor.Track88.helpers_degree,
    `RhoFloor.Track88.tree_budget,
    `RhoFloor.Track88.path_degree,
    `RhoFloor.Track88.retain_gate,
    `RhoFloor.Track88.extended_count,
    `RhoFloor.Track88.dropped_wire,
    `RhoFloor.Track88.product_degree,
    `RhoFloor.Track88.local_degree,
    `RhoFloor.Track88.local_failure,
    `RhoFloor.Track88.freeze_coins,
    `RhoFloor.Track88.rank_ceiling,
    `RhoFloor.Track88.transcript,
    `RhoFloor.Track88.graph_floor,
    `RhoFloor.Track88.hard_graph,
    `RhoFloor.Track88.restrict_onto,
    `RhoFloor.Track88.fresh_masks,
    `RhoFloor.Track88.random_union,
    `RhoFloor.Track88.eight_means,
    `RhoFloor.Track88.pair_verifier,
    `RhoFloor.Track88.direct_error,
    `RhoFloor.Track88.clock_padding,
    `RhoFloor.Track88.dependent_count,
    `RhoFloor.Track88.flat_budget,
    `RhoFloor.Track88.uniform_coordinates,
    `RhoFloor.Track88.prefix_probability,
    `RhoFloor.Track88.flat_union,
    `RhoFloor.Track88.leaf_floor,
    `RhoFloor.Track88.dominance,
    `RhoFloor.Track88.perturbation,
    `RhoFloor.Track88.penalty_mean,
    `RhoFloor.Track88.perfect,
    `RhoFloor.Track88.sound,
    `RhoFloor.Track88.summed_error,
    `RhoFloor.Track88.threshold,
    `RhoFloor.Track88.unary_impossible,
    `RhoFloor.Track88.ball_injective,
    `RhoFloor.Track88.majority_rank,
    `RhoFloor.Track88.rank_density,
    `RhoFloor.Track88.wt_step,
    `RhoFloor.Track88.residue_parity,
    `RhoFloor.Track88.modular_witness,
    `RhoFloor.Track88.chi_step,
    `RhoFloor.Track88.wave_flip,
    `RhoFloor.Track88.wave_step,
    `RhoFloor.Track88.quarter_energy,
    `RhoFloor.Track88.route_tree,
    `RhoFloor.Track88.bit_leaves,
    `RhoFloor.Track88.adaptive_min,
    `RhoFloor.Track88.retained_sequence,
    `RhoFloor.Track88.extended_solver,
    `RhoFloor.Track88.enforce_dense,
    `RhoFloor.Track88.split_walsh,
    `RhoFloor.Track88.cyclic_trace,
    `RhoFloor.Track88.centered_digit,
    `RhoFloor.Track88.strassen,
    `RhoFloor.Track88.exponent_certificate,
    `RhoFloor.Track88.projection_degree,
    `RhoFloor.Track88.identity_witness,
    `RhoFloor.Track88.fourth_filter,
    `RhoFloor.Track88.mod_four_energy,
    `RhoFloor.Track88.mod_four_obstruction,
    `RhoFloor.Track88.phase_four_obstruction,
    `RhoFloor.Track88.parity_cut,
    `RhoFloor.Track88.slice_quadratic,
    `RhoFloor.Track88.static_degree,
    `RhoFloor.Track88.adaptive_helpers,
    `RhoFloor.Track88.greedy_support,
    `RhoFloor.Track88.independent_ratio,
    `RhoFloor.Track88.negative_weight,
    `RhoFloor.Track88.radix_step,
    `RhoFloor.Track88.split_exponent,
    `RhoFloor.Track88.central75,
    `RhoFloor.Track88.small_correction,
    `RhoFloor.Track88.weighted_tail,
    `RhoFloor.Track88.log_four,
    `RhoFloor.Track88.discard_error,
    `RhoFloor.Track88.markov_masks,
    `RhoFloor.Track88.saved_bits,
    `RhoFloor.Track88.singleton_zero,
    `RhoFloor.Track88.trimmed_transform,
    `RhoFloor.Track88.truncated_support,
    `RhoFloor.Track88.candidate_budget,
    `RhoFloor.Track88.root_filter,
    `RhoFloor.Track88.copy_budget,
    `RhoFloor.Track88.copy_rate,
    `RhoFloor.Track88.joint_cut,
    `RhoFloor.Track88.simulation,
    `RhoFloor.Track88.williams_transfer,
    `RhoFloor.Track88.trim_error,
    `RhoFloor.Track88.singleton_support,
    `RhoFloor.Track88.tensor_sum,
    `RhoFloor.Track88.mask_count,
    `RhoFloor.Track88.tax_trace,
    `RhoFloor.Track88.tax_cutoffs,
    `RhoFloor.Track88.split_tax,
    `RhoFloor.Track88.scale_error,
    `RhoFloor.Track88.join_bags,
    `RhoFloor.Track88.aligned_size,
    `RhoFloor.Track88.grid_hitting,
    `RhoFloor.Track88.path_helly,
    `RhoFloor.Track88.fixed_depth]
  let definitions : Array Name := #[
    `RhoFloor.Track88.Supports,
    `RhoFloor.Track88.point,
    `RhoFloor.Track88.evaluateBall,
    `RhoFloor.Track88.synthesize,
    `RhoFloor.Track88.Block,
    `RhoFloor.Track88.root3,
    `RhoFloor.Track88.singletonSum,
    `RhoFloor.Track88.majoritySign,
    `RhoFloor.Track88.phase,
    `RhoFloor.Track88.adjust,
    `RhoFloor.Track88.mixed,
    `RhoFloor.Track88.periods,
    `RhoFloor.Track88.push,
    `RhoFloor.Track88.drop,
    `RhoFloor.Track88.QuadraticList,
    `RhoFloor.Track88.violation,
    `RhoFloor.Track88.conjunction,
    `RhoFloor.Track88.volume,
    `RhoFloor.Track88.frames,
    `RhoFloor.Track88.Directions,
    `RhoFloor.Track88.Bases,
    `RhoFloor.Track88.ambient,
    `RhoFloor.Track88.Pairs,
    `RhoFloor.Track88.homogeneous,
    `RhoFloor.Track88.mqGraph,
    `RhoFloor.Track88.TranscriptCode,
    `RhoFloor.Track88.graphBits,
    `RhoFloor.Track88.coeff,
    `RhoFloor.Track88.Chain,
    `RhoFloor.Track88.Tree,
    `RhoFloor.Track88.orTest,
    `RhoFloor.Track88.Description,
    `RhoFloor.Track88.restrictMask,
    `RhoFloor.Track88.Masks,
    `RhoFloor.Track88.projectPair,
    `RhoFloor.Track88.triangular,
    `RhoFloor.Track88.maskSpace,
    `RhoFloor.Track88.means,
    `RhoFloor.Track88.readCost,
    `RhoFloor.Track88.dependentPairs,
    `RhoFloor.Track88.FlatIndex,
    `RhoFloor.Track88.alive,
    `RhoFloor.Track88.Fresh,
    `RhoFloor.Track88.val,
    `RhoFloor.Track88.penalty,
    `RhoFloor.Track88.linearCost,
    `RhoFloor.Track88.total,
    `RhoFloor.Track88.weight,
    `RhoFloor.Track88.low,
    `RhoFloor.Track88.maj,
    `RhoFloor.Track88.timesTable,
    `RhoFloor.Track88.augmented,
    `RhoFloor.Track88.wt,
    `RhoFloor.Track88.modThree,
    `RhoFloor.Track88.wave,
    `RhoFloor.Track88.spectrum,
    `RhoFloor.Track88.modFour,
    `RhoFloor.Track88.alternating,
    `RhoFloor.Track88.deleted,
    `RhoFloor.Track88.correction,
    `RhoFloor.Track88.binLower,
    `RhoFloor.Track88.charBlock,
    `RhoFloor.Track88.blockSum,
    `RhoFloor.Track88.singletons,
    `RhoFloor.Track88.trimmed]
  let mut foundDefs : Std.HashSet Name := {}
  let mut distinct : Std.HashSet Name := {}
  let mut names := #[]
  let mut sourceCompThms := #[]
  let mut umbrellaSourceThms := #[]
  let mut genHelpers := #[]
  let mut hidden : Nat := 0
  let mut count : Nat := 0
  for m in env.header.moduleNames do
    unless m.toString.startsWith "RhoFloor.Frontier.Track88" do continue
    let some idx := env.getModuleIdx? m | throwError "Missing {m}"
    let dt := env.header.moduleData[idx.toNat]!
    unless dt.constNames.size == dt.constants.size && !dt.constNames.isEmpty do
      throwError "Incomplete module {m}"
    for i in [:dt.constNames.size] do
      let n := dt.constNames[i]!
      let ci := dt.constants[i]!
      unless ci.name == n do throwError "Inconsistent kernel name {n}"
      distinct := distinct.insert n
      if let .defnInfo _ := ci then
        if (Lean.declRangeExt.find? env n).isSome && (env.getProjectionFnInfo? n).isNone then
          unless definitions.contains n do throwError "Unexpected source definition {n}"
          foundDefs := foundDefs.insert n
      if !isPrivateName n && ci.isTheorem then
        if (env.getProjectionFnInfo? n).isSome then
          genHelpers := genHelpers.push n
        else if (Lean.declRangeExt.find? env n).isSome then
          if m == `RhoFloor.Frontier.Track88 then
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
  unless count == 31 do throwError "Module count mismatch"
  let capstoneName := `RhoFloor.Track88.track88_master_capstone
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
  IO.println s!"PASS {count} modules {names.size} module entries {names.size-hidden} public {hidden} private"
  IO.println s!"PASS completeness {sourceCompThms.size} component source theorems + {umbrellaSourceThms.size} capstone = {sourceCompThms.size + umbrellaSourceThms.size}, {genHelpers.size} generated helpers"
  IO.println s!"PASS {distinct.size} distinct kernel names"
  let _ ← dependencies env names
  let reached ← dependencies env #[capstoneName]
  for n in definitions do
    unless foundDefs.contains n && reached.contains n do
      throwError "Missing or unreachable source definition {n}"
  unless foundDefs.size == definitions.size do throwError "Definition roster mismatch"
  IO.println s!"PASS capstone reaches {foundDefs.size}/{definitions.size} source definitions and abbreviations"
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
    if entry.fileName.startsWith "Track88" && entry.fileName.endsWith ".lean" then
      let mod := Name.str `RhoFloor.Frontier (entry.fileName.dropEnd 5).toString
      imports := imports.push ({ module := mod, importAll := true } : Lean.Import)
  let env ← Lean.importModules (imports.qsort fun a b => Name.lt a.module b.module) {} (trustLevel := 0) (level := .private)
  let _ ← audit.toIO { fileName := "Audit.lean", fileMap := default } { env := env }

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
  let mut count := 0
  let mut reached := 0
  let mut explicitDefs := 0
  for (n, ci) in locals do
    if let .defnInfo _ := ci then
      if (Lean.declRangeExt.find? env n).isSome then explicitDefs := explicitDefs + 1
      if seen.contains n then reached := reached + 1
      else throwError "Unreachable audit definition {n}"
      count := count + 1
  -- Lean gives run_cmd the keyword as its reference. Recover the whole command.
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
    IO.println s!"PASS main reaches {reached}/{count} audit definitions ({explicitDefs} source)"
