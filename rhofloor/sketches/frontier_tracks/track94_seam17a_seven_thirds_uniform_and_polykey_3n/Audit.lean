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

/-- Use the same renderer as the published transcript. A fresh frontend loads
the notation extensions that the private kernel import does not initialize. -/
private def checkSignatures (capstone : Name) : IO (Array Name) := do
  let expected : Array Name := #[
    `RhoFloor.Track94.interpolation_ceiling,
    `RhoFloor.Track94.log_ceiling,
    `RhoFloor.Track94.fixed_grading,
    `RhoFloor.Track94.prefix_tradeoff,
    `RhoFloor.Track94.kernel_count,
    `RhoFloor.Track94.flat_union,
    `RhoFloor.Track94.parity_split,
    `RhoFloor.Track94.edge_test,
    `RhoFloor.Track94.chain_clean,
    `RhoFloor.Track94.product_grade,
    `RhoFloor.Track94.affine_substitution,
    `RhoFloor.Track94.chart_test,
    `RhoFloor.Track94.local_grades,
    `RhoFloor.Track94.tensor_delta,
    `RhoFloor.Track94.first_one,
    `RhoFloor.Track94.rm_dimension,
    `RhoFloor.Track94.triangular_dimension,
    `RhoFloor.Track94.chain_volume,
    `RhoFloor.Track94.support_eq,
    `RhoFloor.Track94.interval_delta,
    `RhoFloor.Track94.mon_eval,
    `RhoFloor.Track94.ball_delta,
    `RhoFloor.Track94.face_check,
    `RhoFloor.Track94.dual_criterion,
    `RhoFloor.Track94.rm_surjective,
    `RhoFloor.Track94.entropy_crossing,
    `RhoFloor.Track94.crossing_exists,
    `RhoFloor.Track94.entropy_tangent,
    `RhoFloor.Track94.identity_ceiling,
    `RhoFloor.Track94.prefix_witness,
    `RhoFloor.Track94.toy_steps,
    `RhoFloor.Track94.toy_charges,
    `RhoFloor.Track94.three_shears,
    `RhoFloor.Track94.shear_kernel,
    `RhoFloor.Track94.inverse_kernel,
    `RhoFloor.Track94.half_remainder,
    `RhoFloor.Track94.repeated_mixing,
    `RhoFloor.Track94.adaptive_transfer,
    `RhoFloor.Track94.chance_union,
    `RhoFloor.Track94.fourier_average,
    `RhoFloor.Track94.conditional_bias,
    `RhoFloor.Track94.cheap_flat,
    `RhoFloor.Track94.graph_recovery,
    `RhoFloor.Track94.graph_rank,
    `RhoFloor.Track94.chart_population,
    `RhoFloor.Track94.chart_miss,
    `RhoFloor.Track94.independent_charts,
    `RhoFloor.Track94.global_rate,
    `RhoFloor.Track94.affine_pairs,
    `RhoFloor.Track94.affine_hit,
    `RhoFloor.Track94.weighted_error,
    `RhoFloor.Track94.invisible,
    `RhoFloor.Track94.adaptive_step,
    `RhoFloor.Track94.suffix_hybrid,
    `RhoFloor.Track94.switched_moment,
    `RhoFloor.Track94.field_masks,
    `RhoFloor.Track94.matching_bias,
    `RhoFloor.Track94.crossing_law,
    `RhoFloor.Track94.matching_agreement,
    `RhoFloor.Track94.involution_prices,
    `RhoFloor.Track94.cubic_expansion,
    `RhoFloor.Track94.cubic_failure,
    `RhoFloor.Track94.program_failure,
    `RhoFloor.Track94.combined_clean,
    `RhoFloor.Track94.same_key,
    `RhoFloor.Track94.checked_log,
    `RhoFloor.Track94.log_two_bounds,
    `RhoFloor.Track94.eliminate_last,
    `RhoFloor.Track94.all_proper_masks,
    `RhoFloor.Track94.crossing_forces,
    `RhoFloor.Track94.prescriptions,
    `RhoFloor.Track94.recurrence_constants,
    `RhoFloor.Track94.matching_induction,
    `RhoFloor.Track94.crossing_pairs,
    `RhoFloor.Track94.cubic_match,
    `RhoFloor.Track94.opposite_cells,
    `RhoFloor.Track94.long_failure,
    `RhoFloor.Track94.bernoulli_power,
    `RhoFloor.Track94.centered_moment,
    `RhoFloor.Track94.even_matching,
    `RhoFloor.Track94.active_pair,
    `RhoFloor.Track94.parity_add,
    `RhoFloor.Track94.cancel_seed,
    `RhoFloor.Track94.orientation_bias,
    `RhoFloor.Track94.bias_width,
    `RhoFloor.Track94.cubic_loss,
    `RhoFloor.Track94.key_rates,
    `RhoFloor.Track94.key_conclusion,
    `RhoFloor.Track94.rank_deficit,
    `RhoFloor.Track94.coupon_iteration,
    `RhoFloor.Track94.normalization,
    `RhoFloor.Track94.thin_marginals,
    `RhoFloor.Track94.grade_budget,
    `RhoFloor.Track94.uniform_rate,
    `RhoFloor.Track94.sample_cost,
    `RhoFloor.Track94.crossing_value,
    `RhoFloor.Track94.simplex_optimum,
    `RhoFloor.Track94.paired_rate,
    `RhoFloor.Track94.tower_irreducible,
    `RhoFloor.Track94.relative_seed,
    `RhoFloor.Track94.tower_width,
    `RhoFloor.Track94.combine_assoc,
    `RhoFloor.Track94.power_and_sum,
    `RhoFloor.Track94.shear_success,
    `RhoFloor.Track94.first_round,
    `RhoFloor.Track94.simultaneous_escape,
    `RhoFloor.Track94.grade_sum,
    `RhoFloor.Track94.actual_uniform_bound,
    `RhoFloor.Track94.center_escape,
    `RhoFloor.Track94.split_volume,
    `RhoFloor.Track94.grade2_certificate,
    `RhoFloor.Track94.grade3_certificate,
    `RhoFloor.Track94.grade5_certificate,
    `RhoFloor.Track94.grade_counts,
    `RhoFloor.Track94.sixteen_bias]
  let brief ← IO.FS.readFile "sketches/frontier_tracks/track94_seam17a_seven_thirds_uniform_and_polykey_3n/BRIEF.md"
  let [prose, block] := brief.splitOn "```lean\n" | throw (IO.userError "Missing unique signature block")
  let [pinned, ""] := block.splitOn "```\n" | throw (IO.userError "Malformed signature block")
  unless prose.contains s!"`{capstone}`" do throw (IO.userError "Missing capstone name")
  let queries := expected.toList.map fun n => s!"#check @{n}\n"
  let script := "import RhoFloor.Frontier.Track94\n" ++ String.join queries
  let rendered ← IO.Process.run {
    cmd := "lean"
    args := #["-DautoImplicit=false", "-DrelaxedAutoImplicit=false", "-DwarningAsError=true", "--stdin"]
  } (some script)
  unless rendered == pinned do
    throw (IO.userError "Kernel signature transcript differs from BRIEF.md")
  IO.println s!"PASS {expected.size} exact component signatures from BRIEF.md"
  return expected

private def audit (expected : Array Name) (capstoneName : Name) : MetaM Unit := do
  let env := (← getEnv).setExporting false
  let definitions : Array Name := #[
    `RhoFloor.Track94.Hits,
    `RhoFloor.Track94.onesAt,
    `RhoFloor.Track94.High,
    `RhoFloor.Track94.column,
    `RhoFloor.Track94.splitEntropy,
    `RhoFloor.Track94.steps,
    `RhoFloor.Track94.toyMap,
    `RhoFloor.Track94.toyMass,
    `RhoFloor.Track94.toyStep,
    `RhoFloor.Track94.changed,
    `RhoFloor.Track94.shear,
    `RhoFloor.Track94.triple,
    `RhoFloor.Track94.advance,
    `RhoFloor.Track94.evolve,
    `RhoFloor.Track94.chance,
    `RhoFloor.Track94.labelGraph,
    `RhoFloor.Track94.shiftError,
    `RhoFloor.Track94.completed,
    `RhoFloor.Track94.switched,
    `RhoFloor.Track94.active,
    `RhoFloor.Track94.MaskLaw,
    `RhoFloor.Track94.cubics,
    `RhoFloor.Track94.oddSum,
    `RhoFloor.Track94.checkLog,
    `RhoFloor.Track94.selectedParity,
    `RhoFloor.Track94.bm,
    `RhoFloor.Track94.slot,
    `RhoFloor.Track94.paritySign,
    `RhoFloor.Track94.optimum,
    `RhoFloor.Track94.combine,
    `RhoFloor.Track94.tupleLaw,
    `RhoFloor.Track94.pointMass,
    `RhoFloor.Track94.truthWord,
    `RhoFloor.Track94.weightFive,
    `RhoFloor.Track94.checkRows,
    `RhoFloor.Track94.rows2,
    `RhoFloor.Track94.rows3,
    `RhoFloor.Track94.rows5]
  let mut foundDefs : Std.HashSet Name := {}
  let mut distinct : Std.HashSet Name := {}
  let mut names := #[]
  let mut sourceCompThms := #[]
  let mut umbrellaSourceThms := #[]
  let mut genHelpers := #[]
  let mut hidden : Nat := 0
  let mut count : Nat := 0
  for m in env.header.moduleNames do
    unless m.toString.startsWith "RhoFloor.Frontier.Track94" do continue
    let some idx := env.getModuleIdx? m | throwError "Missing {m}"
    let dt := env.header.moduleData[idx.toNat]!
    unless dt.constNames.size == dt.constants.size && !dt.constNames.isEmpty do
      throwError "Incomplete module {m}"
    for i in [:dt.constNames.size] do
      let n := dt.constNames[i]!
      let ci := dt.constants[i]!
      unless ci.name == n do throwError "Inconsistent kernel name {n}"
      distinct := distinct.insert n
      if ci matches .defnInfo _ | .opaqueInfo _ then
        if (Lean.declRangeExt.find? env n).isSome && (env.getProjectionFnInfo? n).isNone then
          unless definitions.contains n do throwError "Unexpected source definition {n}"
          foundDefs := foundDefs.insert n
      if !isPrivateName n && ci.isTheorem then
        if (env.getProjectionFnInfo? n).isSome then
          genHelpers := genHelpers.push n
        else if (Lean.declRangeExt.find? env n).isSome then
          if m == `RhoFloor.Frontier.Track94 then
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
  unless count == 28 do throwError "Module count mismatch"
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
  let mut totalDefs := 0
  for n in names do
    if (← getConstInfo n) matches .defnInfo _ | .opaqueInfo _ then
      totalDefs := totalDefs + 1
      unless reached.contains n do throwError "Unreachable kernel definition {n}"
  IO.println s!"PASS capstone reaches all {totalDefs} kernel definitions"
  for n in definitions do
    unless foundDefs.contains n && reached.contains n do
      throwError "Missing or unreachable source definition {n}"
  unless foundDefs.size == definitions.size do throwError "Definition roster mismatch"
  IO.println s!"PASS capstone reaches {foundDefs.size}/{definitions.size} source definitions and abbreviations"
  do
    let cap ← getConstInfo capstoneName
    unless cap.levelParams.isEmpty do throwError "Unexpected capstone universe parameters"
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
      -- The brief specifies the capstone by ordered conjunction of its leaves.
      unless Expr.equal actual (← getConstInfo n).type do throwError "Noncanonical conjunct for {n}"
      let wanted ← inferType (← mkConstWithFreshMVarLevels n)
      unless ← isDefEq actual wanted do throwError "Type mismatch for {n}"
      unless witness.isConstOf n do throwError "Wrong proof for {n}"
    IO.println s!"PASS exact capstone conjuncts, isDefEq and proof constants {expected.size}/{expected.size}"

def main : IO Unit := do
  let capstoneName := `RhoFloor.Track94.track94_master_capstone
  let expected ← checkSignatures capstoneName
  Lean.initSearchPath (← Lean.findSysroot)
  let mut imports := #[]
  for entry in ← System.FilePath.readDir "RhoFloor/Frontier" do
    if entry.fileName.startsWith "Track94" && entry.fileName.endsWith ".lean" then
      let mod := Name.str `RhoFloor.Frontier (entry.fileName.dropEnd 5).toString
      imports := imports.push ({ module := mod, importAll := true } : Lean.Import)
  let env ← Lean.importModules (imports.qsort fun a b => Name.lt a.module b.module) {} (trustLevel := 0) (level := .private)
  let _ ← (audit expected capstoneName).toIO { fileName := "Audit.lean", fileMap := default } { env := env }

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
    if ci matches .defnInfo _ | .opaqueInfo _ then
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
    -- Release the private import before --run invokes main in this process.
    -- The prefix ends immediately before this command, so the child runs once.
    let before := String.Pos.Raw.extract source 0 start
    let result ← IO.Process.output {
      cmd := "lean"
      args := #["-DautoImplicit=false", "-DrelaxedAutoImplicit=false", "-DwarningAsError=true", "--stdin"]
    } (some (before ++ "run_cmd do main\n"))
    unless result.exitCode == 0 do throwError "{result.stdout}{result.stderr}"
    IO.print result.stdout
    IO.println s!"PASS main reaches {reached}/{count} audit definitions ({explicitDefs} source)"
