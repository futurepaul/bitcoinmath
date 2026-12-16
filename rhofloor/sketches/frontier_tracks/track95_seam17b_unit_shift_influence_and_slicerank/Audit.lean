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
  unless base.qsort Name.lt == #[`propext,`Classical.choice,`Quot.sound] do
    throw (IO.userError "Unexpected foundation set")
  IO.println s!"Closure {seen.size} constants, assumptions {base.qsort Name.lt}"
  return seen

private def isGeneratedHelper (n : Name) : Bool :=
  match n with
  | .str _ s =>
    s.startsWith "eq_" || s.startsWith "_proof_" || s.startsWith "_simp_" ||
    s == "sizeOf_spec" || s == "ofNat_ctorIdx" || s == "brecOn" ||
    s == "injEq" || s.startsWith "noConfusion" || s == "casesOn" ||
    s == "congr_simp" || s == "_unary" || s == "below" || s == "ibelow" || s == "recOn"
  | _ => false

private def audit : MetaM Unit := do
  let env := (← getEnv).setExporting false
  let expected : Array Name := #[
    `RhoFloor.Track95.ripple_chain,
    `RhoFloor.Track95.ripple_eval,
    `RhoFloor.Track95.addition_optimal,
    `RhoFloor.Track95.boundary_step,
    `RhoFloor.Track95.boundary_expansion,
    `RhoFloor.Track95.character_prod,
    `RhoFloor.Track95.arbitrary_phase,
    `RhoFloor.Track95.bucket_exact,
    `RhoFloor.Track95.bucket_mod,
    `RhoFloor.Track95.bucket_bound,
    `RhoFloor.Track95.centered_unique,
    `RhoFloor.Track95.clause_capacity,
    `RhoFloor.Track95.three_capacity,
    `RhoFloor.Track95.degree_floor,
    `RhoFloor.Track95.xor_capacity,
    `RhoFloor.Track95.carry_bit,
    `RhoFloor.Track95.addition_minimum,
    `RhoFloor.Track95.picnic_bills,
    `RhoFloor.Track95.primitive_bills,
    `RhoFloor.Track95.potential_start,
    `RhoFloor.Track95.condition_step,
    `RhoFloor.Track95.rank_cap,
    `RhoFloor.Track95.below_half,
    `RhoFloor.Track95.williams_transfer,
    `RhoFloor.Track95.raw_blend,
    `RhoFloor.Track95.factor_permutation,
    `RhoFloor.Track95.full_coefficient,
    `RhoFloor.Track95.suffix_filling,
    `RhoFloor.Track95.route_sound,
    `RhoFloor.Track95.branch_average,
    `RhoFloor.Track95.paid_pair,
    `RhoFloor.Track95.clause_compiled,
    `RhoFloor.Track95.clause_mass,
    `RhoFloor.Track95.score_gap,
    `RhoFloor.Track95.seed_lower,
    `RhoFloor.Track95.seed_zero,
    `RhoFloor.Track95.compiled_average,
    `RhoFloor.Track95.honest_pair,
    `RhoFloor.Track95.cover_event,
    `RhoFloor.Track95.fixed_cover,
    `RhoFloor.Track95.all_cuts,
    `RhoFloor.Track95.mixed_count,
    `RhoFloor.Track95.marginal,
    `RhoFloor.Track95.alteration_mean,
    `RhoFloor.Track95.hitting_set,
    `RhoFloor.Track95.grouped_parity,
    `RhoFloor.Track95.density_certificate,
    `RhoFloor.Track95.retained_cost,
    `RhoFloor.Track95.limiting_curve,
    `RhoFloor.Track95.support_bound,
    `RhoFloor.Track95.difference_cost,
    `RhoFloor.Track95.heap_obstruction,
    `RhoFloor.Track95.multi_succ,
    `RhoFloor.Track95.multi_zero,
    `RhoFloor.Track95.quadratic_distance,
    `RhoFloor.Track95.direct_distance,
    `RhoFloor.Track95.parity_bias,
    `RhoFloor.Track95.additive_embedding,
    `RhoFloor.Track95.compiler_bill,
    `RhoFloor.Track95.binomial_bill,
    `RhoFloor.Track95.weighted_masks,
    `RhoFloor.Track95.balanced_bound,
    `RhoFloor.Track95.unequal_masks,
    `RhoFloor.Track95.unequal_bound,
    `RhoFloor.Track95.rectangle_slack,
    `RhoFloor.Track95.raw_index,
    `RhoFloor.Track95.heap_equation,
    `RhoFloor.Track95.heap_injective,
    `RhoFloor.Track95.heap_inverse,
    `RhoFloor.Track95.heap_quarter,
    `RhoFloor.Track95.self_below,
    `RhoFloor.Track95.below_trans,
    `RhoFloor.Track95.below_le,
    `RhoFloor.Track95.below_child,
    `RhoFloor.Track95.left_below,
    `RhoFloor.Track95.right_below,
    `RhoFloor.Track95.disjoint_child,
    `RhoFloor.Track95.below_root,
    `RhoFloor.Track95.oriented,
    `RhoFloor.Track95.single_copy,
    `RhoFloor.Track95.shift_query,
    `RhoFloor.Track95.shared_prefix,
    `RhoFloor.Track95.expected_budget,
    `RhoFloor.Track95.error_budget,
    `RhoFloor.Track95.decision_gap,
    `RhoFloor.Track95.word_transfer,
    `RhoFloor.Track95.padding_clock,
    `RhoFloor.Track95.pairing_count,
    `RhoFloor.Track95.mask_moment,
    `RhoFloor.Track95.heavy_tail,
    `RhoFloor.Track95.powering_tail,
    `RhoFloor.Track95.reference_domination,
    `RhoFloor.Track95.walk_domination,
    `RhoFloor.Track95.honest_walk,
    `RhoFloor.Track95.decoder_gap,
    `RhoFloor.Track95.doubled_penalty,
    `RhoFloor.Track95.unary_difference,
    `RhoFloor.Track95.fourth_criterion,
    `RhoFloor.Track95.raw_add,
    `RhoFloor.Track95.pivot_count,
    `RhoFloor.Track95.pivot_selection,
    `RhoFloor.Track95.permutation_route,
    `RhoFloor.Track95.signed_projection_route,
    `RhoFloor.Track95.conditional_shift,
    `RhoFloor.Track95.common_shift,
    `RhoFloor.Track95.flat_character,
    `RhoFloor.Track95.key_rectangles,
    `RhoFloor.Track95.key_size,
    `RhoFloor.Track95.tile,
    `RhoFloor.Track95.sparse_correction,
    `RhoFloor.Track95.affine_input,
    `RhoFloor.Track95.share_translation,
    `RhoFloor.Track95.estimator_clock,
    `RhoFloor.Track95.influence_exclusion,
    `RhoFloor.Track95.zero_word_rejection,
    `RhoFloor.Track95.finite_nonvacuity,
    `RhoFloor.Track95.earlier,
    `RhoFloor.Track95.heap_circuit,
    `RhoFloor.Track95.half_threshold,
    `RhoFloor.Track95.raw_cover,
    `RhoFloor.Track95.leaf_certificate,
    `RhoFloor.Track95.square_root_row,
    `RhoFloor.Track95.random_leaves,
    `RhoFloor.Track95.delta_equation,
    `RhoFloor.Track95.subtree_local,
    `RhoFloor.Track95.toggle_node,
    `RhoFloor.Track95.toggle_outside,
    `RhoFloor.Track95.boundary_flip,
    `RhoFloor.Track95.top_add,
    `RhoFloor.Track95.top_const,
    `RhoFloor.Track95.top_product,
    `RhoFloor.Track95.vector_span,
    `RhoFloor.Track95.polar_surjective,
    `RhoFloor.Track95.pair_minimum,
    `RhoFloor.Track95.goldreich,
    `RhoFloor.Track95.lowmc_minimum,
    `RhoFloor.Track95.odd_cube,
    `RhoFloor.Track95.mimc_minimum,
    `RhoFloor.Track95.walk_append,
    `RhoFloor.Track95.cube_walk,
    `RhoFloor.Track95.tagged_walk]
  let definitions : Array Name := #[
    `RhoFloor.Track95.ripple,
    `RhoFloor.Track95.boundaryForm,
    `RhoFloor.Track95.digit,
    `RhoFloor.Track95.paritySign,
    `RhoFloor.Track95.mon,
    `RhoFloor.Track95.masks,
    `RhoFloor.Track95.bucket,
    `RhoFloor.Track95.moments,
    `RhoFloor.Track95.carryStep,
    `RhoFloor.Track95.carry,
    `RhoFloor.Track95.high,
    `RhoFloor.Track95.schedule,
    `RhoFloor.Track95.potential,
    `RhoFloor.Track95.triangularOffset,
    `RhoFloor.Track95.mc,
    `RhoFloor.Track95.blend,
    `RhoFloor.Track95.multi,
    `RhoFloor.Track95.literal,
    `RhoFloor.Track95.violation,
    `RhoFloor.Track95.rejection,
    `RhoFloor.Track95.realizes,
    `RhoFloor.Track95.pairWeights,
    `RhoFloor.Track95.pairSigns,
    `RhoFloor.Track95.singles,
    `RhoFloor.Track95.clauseCost,
    `RhoFloor.Track95.compiledSeed,
    `RhoFloor.Track95.gateHits,
    `RhoFloor.Track95.coverEvent,
    `RhoFloor.Track95.toss,
    `RhoFloor.Track95.trial,
    `RhoFloor.Track95.misses,
    `RhoFloor.Track95.weight,
    `RhoFloor.Track95.rawBit,
    `RhoFloor.Track95.node,
    `RhoFloor.Track95.unheap,
    `RhoFloor.Track95.heap,
    `RhoFloor.Track95.rootBit,
    `RhoFloor.Track95.below,
    `RhoFloor.Track95.influence,
    `RhoFloor.Track95.budget,
    `RhoFloor.Track95.tally,
    `RhoFloor.Track95.oddPairs,
    `RhoFloor.Track95.evenWords,
    `RhoFloor.Track95.maskWeight,
    `RhoFloor.Track95.decode,
    `RhoFloor.Track95.edge,
    `RhoFloor.Track95.toll,
    `RhoFloor.Track95.second,
    `RhoFloor.Track95.direct,
    `RhoFloor.Track95.slopes,
    `RhoFloor.Track95.pivot,
    `RhoFloor.Track95.pivots,
    `RhoFloor.Track95.forbidden,
    `RhoFloor.Track95.apart,
    `RhoFloor.Track95.height,
    `RhoFloor.Track95.Wiring,
    `RhoFloor.Track95.pad,
    `RhoFloor.Track95.layout,
    `RhoFloor.Track95.Step,
    `RhoFloor.Track95.Route,
    `RhoFloor.Track95.readWire,
    `RhoFloor.Track95.sliced,
    `RhoFloor.Track95.sharedBasis,
    `RhoFloor.Track95.flip,
    `RhoFloor.Track95.designated,
    `RhoFloor.Track95.rails,
    `RhoFloor.Track95.baseEdge,
    `RhoFloor.Track95.compiledInstance,
    `RhoFloor.Track95.modelSigns,
    `RhoFloor.Track95.modelWeights,
    `RhoFloor.Track95.modelTests,
    `RhoFloor.Track95.roundTrip,
    `RhoFloor.Track95.inputMasks,
    `RhoFloor.Track95.prior,
    `RhoFloor.Track95.products,
    `RhoFloor.Track95.moved,
    `RhoFloor.Track95.toggleSet,
    `RhoFloor.Track95.top,
    `RhoFloor.Track95.represented,
    `RhoFloor.Track95.polar,
    `RhoFloor.Track95.boxLeft,
    `RhoFloor.Track95.boxRight,
    `RhoFloor.Track95.Walk,
    `RhoFloor.Track95.Neighbor,
    `RhoFloor.Track95.Site,
    `RhoFloor.Track95.adjacent,
    `RhoFloor.Track95.walkBound]
  let mut foundDefs : Std.HashSet Name := {}
  let mut distinct : Std.HashSet Name := {}
  let mut names := #[]
  let mut sourceCompThms := #[]
  let mut umbrellaSourceThms := #[]
  let mut genHelpers := #[]
  let mut hidden : Nat := 0
  let mut count : Nat := 0
  for m in env.header.moduleNames do
    unless m.toString.startsWith "RhoFloor.Frontier.Track95" do continue
    let some idx := env.getModuleIdx? m | throwError "Missing {m}"
    let dt := env.header.moduleData[idx.toNat]!
    unless dt.constNames.size == dt.constants.size && !dt.constNames.isEmpty do
      throwError "Incomplete module {m}"
    for i in [:dt.constNames.size] do
      let n := dt.constNames[i]!
      let ci := dt.constants[i]!
      unless ci.name == n do throwError "Inconsistent kernel name {n}"
      distinct := distinct.insert n
      if (match ci with | .defnInfo _ | .opaqueInfo _ => true | _ => false) then
        if (Lean.declRangeExt.find? env n).isSome && (env.getProjectionFnInfo? n).isNone then
          unless definitions.contains n do throwError "Unexpected source definition {n}"
          foundDefs := foundDefs.insert n
      if !isPrivateName n && ci.isTheorem then
        if (env.getProjectionFnInfo? n).isSome then
          genHelpers := genHelpers.push n
        else if (Lean.declRangeExt.find? env n).isSome then
          if m == `RhoFloor.Frontier.Track95 then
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
  unless count == 27 do throwError "Module count mismatch"
  let capstoneName := `RhoFloor.Track95.track95_master_capstone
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
  let mut compiled := 0
  for n in names do
    let ci ← getConstInfo n
    match ci with
    | .defnInfo _ | .opaqueInfo _ =>
      unless reached.contains n do throwError "Unreachable {n}"
      compiled := compiled + 1
    | _ => pure ()
  IO.println s!"PASS {compiled} kernel definitions"
  for n in definitions do
    unless foundDefs.contains n && reached.contains n do
      throwError "Missing or unreachable source definition {n}"
  unless foundDefs.size == definitions.size do throwError "Definition roster mismatch"
  IO.println s!"PASS capstone reaches {foundDefs.size}/{definitions.size} source definitions and abbreviations"
  let mut signatures := ""
  for n in expected ++ definitions do
    let ci ← getConstInfo n
    let rendered ← ppExpr ci.type
    let line := (rendered.pretty 1000000).replace "\n" " "
    let typeHash := hash ci.type
    signatures := signatures ++ s!"{n} : {line}  [kernel {typeHash}]\n"
  let brief ← IO.FS.readFile "sketches/frontier_tracks/track95_seam17b_unit_shift_influence_and_slicerank/BRIEF.md"
  let [_, rows] := brief.splitOn "<!-- kernel signatures -->\n~~~text\n"
    | throwError "Missing or duplicate signature section"
  unless rows == signatures ++ "~~~\n" do throwError "BRIEF signature mismatch"
  IO.println s!"PASS exact BRIEF signatures {expected.size} theorems and {definitions.size} definitions"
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
    if entry.fileName.startsWith "Track95" && entry.fileName.endsWith ".lean" then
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
    if (match ci with | .defnInfo _ | .opaqueInfo _ => true | _ => false) then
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
