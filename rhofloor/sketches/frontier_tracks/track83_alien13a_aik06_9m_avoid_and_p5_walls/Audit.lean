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
    s.startsWith "eq_" || s.startsWith "_proof_" || s.startsWith "_simp_" ||
    s == "sizeOf_spec" || s == "ofNat_ctorIdx" || s == "brecOn" ||
    s == "injEq" || s.startsWith "noConfusion" || s == "casesOn" ||
    s == "below" || s == "ibelow" || s == "recOn"
  | _ => false

private def audit : MetaM Unit := do
  let env := (← getEnv).setExporting false
  let expected : Array Name := #[
    `RhoFloor.Track83.masks,
    `RhoFloor.Track83.atlas_three,
    `RhoFloor.Track83.atlas_four,
    `RhoFloor.Track83.atlas_union,
    `RhoFloor.Track83.parity_uac,
    `RhoFloor.Track83.atlas_masks,
    `RhoFloor.Track83.fits_shape,
    `RhoFloor.Track83.signed_avoid,
    `RhoFloor.Track83.priced_avoid,
    `RhoFloor.Track83.apply_plan,
    `RhoFloor.Track83.greedy12,
    `RhoFloor.Track83.greedy20,
    `RhoFloor.Track83.greedy9,
    `RhoFloor.Track83.greedy16,
    `RhoFloor.Track83.single_block,
    `RhoFloor.Track83.three_blocks,
    `RhoFloor.Track83.top_fiber,
    `RhoFloor.Track83.entry_masks,
    `RhoFloor.Track83.stretch_gap,
    `RhoFloor.Track83.slot_count,
    `RhoFloor.Track83.last_slot_count,
    `RhoFloor.Track83.regular_entry,
    `RhoFloor.Track83.last_entry,
    `RhoFloor.Track83.end_bound,
    `RhoFloor.Track83.optimal_margin,
    `RhoFloor.Track83.endpoint_cost,
    `RhoFloor.Track83.rank_two,
    `RhoFloor.Track83.factor,
    `RhoFloor.Track83.pure_plan,
    `RhoFloor.Track83.mixture_plan,
    `RhoFloor.Track83.pure19,
    `RhoFloor.Track83.pure33,
    `RhoFloor.Track83.pure54,
    `RhoFloor.Track83.pure12,
    `RhoFloor.Track83.pure20,
    `RhoFloor.Track83.pure9,
    `RhoFloor.Track83.pure16,
    `RhoFloor.Track83.mixed34,
    `RhoFloor.Track83.mixed21,
    `RhoFloor.Track83.mixed17,
    `RhoFloor.Track83.mixed10,
    `RhoFloor.Track83.finite_karamata,
    `RhoFloor.Track83.forest_collision,
    `RhoFloor.Track83.one_mask,
    `RhoFloor.Track83.two_masks,
    `RhoFloor.Track83.p5_reduction,
    `RhoFloor.Track83.mask_counts,
    `RhoFloor.Track83.upper_det,
    `RhoFloor.Track83.upper_mul,
    `RhoFloor.Track83.random_expansion,
    `RhoFloor.Track83.free_bijective,
    `RhoFloor.Track83.ik02,
    `RhoFloor.Track83.strict_loss,
    `RhoFloor.Track83.karamata,
    `RhoFloor.Track83.bin_chord,
    `RhoFloor.Track83.price_bin,
    `RhoFloor.Track83.tilt_mono,
    `RhoFloor.Track83.continuous_domination,
    `RhoFloor.Track83.gate_library,
    `RhoFloor.Track83.uv_local,
    `RhoFloor.Track83.p5_local,
    `RhoFloor.Track83.aik_outputs,
    `RhoFloor.Track83.aik_sizes,
    `RhoFloor.Track83.hard_shape,
    `RhoFloor.Track83.nc03_lift,
    `RhoFloor.Track83.nc03_22,
    `RhoFloor.Track83.nc03_15,
    `RhoFloor.Track83.nc03_12,
    `RhoFloor.Track83.gadget_uniform,
    `RhoFloor.Track83.triangle_surjective,
    `RhoFloor.Track83.square_missing,
    `RhoFloor.Track83.cancellation,
    `RhoFloor.Track83.collapse_test,
    `RhoFloor.Track83.merge_test,
    `RhoFloor.Track83.repeated_pair_fails,
    `RhoFloor.Track83.repeated_mixture,
    `RhoFloor.Track83.signed_cubic,
    `RhoFloor.Track83.signed_quadratic,
    `RhoFloor.Track83.column_sum,
    `RhoFloor.Track83.triple_sum,
    `RhoFloor.Track83.matrix_randomness,
    `RhoFloor.Track83.tree_slots,
    `RhoFloor.Track83.monomial_census,
    `RhoFloor.Track83.aik_count,
    `RhoFloor.Track83.aik_cubic,
    `RhoFloor.Track83.rank_bounds,
    `RhoFloor.Track83.trace_budget,
    `RhoFloor.Track83.start_budget,
    `RhoFloor.Track83.positive_rank_floor,
    `RhoFloor.Track83.sos_sound,
    `RhoFloor.Track83.arbitrary3,
    `RhoFloor.Track83.arbitrary4,
    `RhoFloor.Track83.arbitrary5,
    `RhoFloor.Track83.tilt_identity,
    `RhoFloor.Track83.shrink_step,
    `RhoFloor.Track83.shrinking_schedule,
    `RhoFloor.Track83.run_unique,
    `RhoFloor.Track83.path_decode,
    `RhoFloor.Track83.path_fiber,
    `RhoFloor.Track83.uv_fiber,
    `RhoFloor.Track83.path_size,
    `RhoFloor.Track83.uv_stretch,
    `RhoFloor.Track83.stretch_ceiling,
    `RhoFloor.Track83.support_bound,
    `RhoFloor.Track83.tag_bias,
    `RhoFloor.Track83.forest_tag,
    `RhoFloor.Track83.literals,
    `RhoFloor.Track83.normalize,
    `RhoFloor.Track83.mass_pos,
    `RhoFloor.Track83.cylinder_mass,
    `RhoFloor.Track83.overlap,
    `RhoFloor.Track83.pair_expectation,
    `RhoFloor.Track83.bias_lower,
    `RhoFloor.Track83.abs_spin,
    `RhoFloor.Track83.collision,
    `RhoFloor.Track83.weighted_woodbury,
    `RhoFloor.Track83.charge_le]
  let mut names := #[]
  let mut sourceCompThms := #[]
  let mut umbrellaSourceThms := #[]
  let mut genHelpers := #[]
  let mut hidden : Nat := 0
  let mut count : Nat := 0
  for m in env.header.moduleNames do
    unless m.toString.startsWith "RhoFloor.Frontier.Track83" do continue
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
          if m == `RhoFloor.Frontier.Track83 then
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
  unless count == 26 do throwError "Module count mismatch"
  let capstoneName := `RhoFloor.Track83.track83_master_capstone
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
  IO.println s!"PASS {count} modules {names.size} declarations {names.size-hidden} public {hidden} private"
  IO.println s!"PASS completeness {sourceCompThms.size} component source theorems + {umbrellaSourceThms.size} capstone = {sourceCompThms.size + umbrellaSourceThms.size}, {genHelpers.size} generated helpers"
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
    if entry.fileName.startsWith "Track83" && entry.fileName.endsWith ".lean" then
      let mod := Name.str `RhoFloor.Frontier (entry.fileName.dropEnd 5).toString
      imports := imports.push ({ module := mod, importAll := true } : Lean.Import)
  let env ← Lean.importModules (imports.qsort fun a b => Name.lt a.module b.module) {} (trustLevel := 0) (level := .private)
  let _ ← audit.toIO { fileName := "Audit.lean", fileMap := default } { env := env }
