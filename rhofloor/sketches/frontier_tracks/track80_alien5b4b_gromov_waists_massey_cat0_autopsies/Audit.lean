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
    `RhoFloor.Track80.Cayley.generator_identity,
    `RhoFloor.Track80.Cayley.gamma_zero,
    `RhoFloor.Track80.Cayley.iter_identity,
    `RhoFloor.Track80.Cayley.cube_card,
    `RhoFloor.Track80.Cayley.square_sum,
    `RhoFloor.Track80.Cayley.uniform_moments,
    `RhoFloor.Track80.Scrambler.killer_linear,
    `RhoFloor.Track80.Scrambler.killer_quadratic,
    `RhoFloor.Track80.Scrambler.killer_exact,
    `RhoFloor.Track80.Coil.hd_self,
    `RhoFloor.Track80.Coil.hd_comm,
    `RhoFloor.Track80.Coil.hd_put,
    `RhoFloor.Track80.Coil.adjacent,
    `RhoFloor.Track80.Coil.seed_ok,
    `RhoFloor.Track80.Coil.doubling,
    `RhoFloor.Track80.Coil.pad,
    `RhoFloor.Track80.Coil.odd_coils,
    `RhoFloor.Track80.Coil.all_coils,
    `RhoFloor.Track80.minimum_projection,
    `RhoFloor.Track80.both_fibers,
    `RhoFloor.Track80.sr_factorization,
    `RhoFloor.Track80.flag_link,
    `RhoFloor.Track80.Counting.mem_words,
    `RhoFloor.Track80.Counting.count_words,
    `RhoFloor.Track80.Counting.quad_dim,
    `RhoFloor.Track80.Counting.pool_step,
    `RhoFloor.Track80.Counting.pool_bound,
    `RhoFloor.Track80.Counting.reachable,
    `RhoFloor.Track80.Counting.reach_bound,
    `RhoFloor.Track80.Counting.triangular_count,
    `RhoFloor.Track80.Counting.random_tail,
    `RhoFloor.Track80.Strata.encode_weighted,
    `RhoFloor.Track80.Strata.compress,
    `RhoFloor.Track80.Strata.encode_partition,
    `RhoFloor.Track80.Strata.partition_count,
    `RhoFloor.Track80.Coil.ends,
    `RhoFloor.Track80.Coil.walk_lower,
    `RhoFloor.Track80.Coil.walk_exact,
    `RhoFloor.Track80.Coil.defect_bound,
    `RhoFloor.Track80.Coil.four_quarters,
    `RhoFloor.Track80.Coil.exponential,
    `RhoFloor.Track80.Coil.escape,
    `RhoFloor.Track80.Boolean.indicator_eval,
    `RhoFloor.Track80.Boolean.onto,
    `RhoFloor.Track80.Boolean.boolean_le,
    `RhoFloor.Track80.Boolean.etale_collapse,
    `RhoFloor.Track80.Boolean.point_differential,
    `RhoFloor.Track80.Boolean.zero_triple,
    `RhoFloor.Track80.coordinate,
    `RhoFloor.Track80.unitA,
    `RhoFloor.Track80.aq,
    `RhoFloor.Track80.prodQ,
    `RhoFloor.Track80.const_mem,
    `RhoFloor.Track80.same_one,
    `RhoFloor.Track80.same_plus,
    `RhoFloor.Track80.global_flat,
    `RhoFloor.Track80.refine_flat,
    `RhoFloor.Track80.raise_flat,
    `RhoFloor.Track80.frozen,
    `RhoFloor.Track80.flat_mul,
    `RhoFloor.Track80.flat_prod,
    `RhoFloor.Track80.flat_scale,
    `RhoFloor.Track80.flat_one,
    `RhoFloor.Track80.split_flat,
    `RhoFloor.Track80.descend,
    `RhoFloor.Track80.sr_affine,
    `RhoFloor.Track80.sr_quad,
    `RhoFloor.Track80.legal_affine,
    `RhoFloor.Track80.legal_flat,
    `RhoFloor.Track80.Tests.degree,
    `RhoFloor.Track80.Tests.linear_degree,
    `RhoFloor.Track80.Koszul.complex,
    `RhoFloor.Track80.Koszul.associative,
    `RhoFloor.Track80.Koszul.leibniz11,
    `RhoFloor.Track80.Koszul.leibniz12,
    `RhoFloor.Track80.Koszul.leibniz13,
    `RhoFloor.Track80.Koszul.leibniz22,
    `RhoFloor.Track80.Koszul.leibniz23,
    `RhoFloor.Track80.Koszul.leibniz14,
    `RhoFloor.Track80.Koszul.cycle,
    `RhoFloor.Track80.Koszul.change_system,
    `RhoFloor.Track80.Koszul.representatives,
    `RhoFloor.Track80.PathRing.cycles,
    `RhoFloor.Track80.PathRing.primitives,
    `RhoFloor.Track80.PathRing.triple_value,
    `RhoFloor.Track80.PathRing.excludes_zero,
    `RhoFloor.Track80.PathRing.path_massey,
    `RhoFloor.Track80.sumCube_eq,
    `RhoFloor.Track80.dual_certificate,
    `RhoFloor.Track80.rank_kernel,
    `RhoFloor.Track80.radical_bound,
    `RhoFloor.Track80.linear_radical,
    `RhoFloor.Track80.isotropic_bound,
    `RhoFloor.Track80.sr_six_lower,
    `RhoFloor.Track80.PathRing.kill,
    `RhoFloor.Track80.PathRing.artinian,
    `RhoFloor.Track80.PathRing.vanishes,
    `RhoFloor.Track80.PathRing.read_pair,
    `RhoFloor.Track80.PathRing.separate,
    `RhoFloor.Track80.drop_wire,
    `RhoFloor.Track80.normalize_gate,
    `RhoFloor.Track80.pigeonhole,
    `RhoFloor.Track80.base_aff,
    `RhoFloor.Track80.base_up,
    `RhoFloor.Track80.lock,
    `RhoFloor.Track80.freeze_prefix,
    `RhoFloor.Track80.lock_triple,
    `RhoFloor.Track80.first_gate,
    `RhoFloor.Track80.second_gate,
    `RhoFloor.Track80.finish_gate,
    `RhoFloor.Track80.last_pair,
    `RhoFloor.Track80.diff_add,
    `RhoFloor.Track80.stable_add,
    `RhoFloor.Track80.affine_stable,
    `RhoFloor.Track80.quadratic_diff,
    `RhoFloor.Track80.zero_link,
    `RhoFloor.Track80.sections_eq,
    `RhoFloor.Track80.glue_dimension,
    `RhoFloor.Track80.glue_nonaffine,
    `RhoFloor.Track80.pointMass_flat_iff,
    `RhoFloor.Track80.pointMass_nonaffine,
    `RhoFloor.Track80.pointMass_glue,
    `RhoFloor.Track80.pointMass_vanishes,
    `RhoFloor.Track80.pointMass_restriction,
    `RhoFloor.Track80.pointMass_three,
    `RhoFloor.Track80.affine_parts,
    `RhoFloor.Track80.to_projection,
    `RhoFloor.Track80.from_projection,
    `RhoFloor.Track80.projection_iff,
    `RhoFloor.Track80.and_degree,
    `RhoFloor.Track80.and_separation,
    `RhoFloor.Track80.and_mc_lower,
    `RhoFloor.Track80.Scrambler.killer_program,
    `RhoFloor.Track80.Scrambler.directions,
    `RhoFloor.Track80.Scrambler.rank_resistant,
    `RhoFloor.Track80.Scrambler.killer_lower,
    `RhoFloor.Track80.Strata.initial,
    `RhoFloor.Track80.Strata.representative,
    `RhoFloor.Track80.Strata.refine_cover,
    `RhoFloor.Track80.Strata.tri_cover,
    `RhoFloor.Track80.Strata.affine_cover,
    `RhoFloor.Track80.Strata.affine_partition,
    `RhoFloor.Track80.Cayley.optimal,
    `RhoFloor.Track80.Cayley.spike_data,
    `RhoFloor.Track80.Cayley.cs,
    `RhoFloor.Track80.Cayley.size_gt,
    `RhoFloor.Track80.Cayley.uniform_sharp,
    `RhoFloor.Track80.Cayley.bounded_dimension,
    `RhoFloor.Track80.Cayley.complete_walk,
    `RhoFloor.Track80.Cayley.loopless_walk,
    `RhoFloor.Track80.dim_A,
    `RhoFloor.Track80.grow,
    `RhoFloor.Track80.generate,
    `RhoFloor.Track80.Tests.bounds,
    `RhoFloor.Track80.Tests.affine,
    `RhoFloor.Track80.interpolate,
    `RhoFloor.Track80.ceiling_fit,
    `RhoFloor.Track80.waist_le,
    `RhoFloor.Track80.waist_spec,
    `RhoFloor.Track80.universal_ceiling,
    `RhoFloor.Track80.hierarchy,
    `RhoFloor.Track80.full_tests,
    `RhoFloor.Track80.subst_of_coords,
    `RhoFloor.Track80.pullQ,
    `RhoFloor.Track80.pullFlat,
    `RhoFloor.Track80.pull_waist,
    `RhoFloor.Track80.retract_waist,
    `RhoFloor.Track80.shift_quad,
    `RhoFloor.Track80.shift_affine,
    `RhoFloor.Track80.subst_linear,
    `RhoFloor.Track80.change_basis,
    `RhoFloor.Track80.translate,
    `RhoFloor.Track80.stabilize,
    `RhoFloor.Track80.budget,
    `RhoFloor.Track80.mc_mono,
    `RhoFloor.Track80.linear_one,
    `RhoFloor.Track80.linear_two,
    `RhoFloor.Track80.linear_three,
    `RhoFloor.Track80.linear_tail,
    `RhoFloor.Track80.linear_large,
    `RhoFloor.Track80.linear_small,
    `RhoFloor.Track80.single_aff,
    `RhoFloor.Track80.single_prod,
    `RhoFloor.Track80.single_flat,
    `RhoFloor.Track80.sr_last,
    `RhoFloor.Track80.sr_witness,
    `RhoFloor.Track80.sr_wall,
    `RhoFloor.Track80.sr_obstruction,
    `RhoFloor.Track80.tri_prefix,
    `RhoFloor.Track80.triangular_wall,
    `RhoFloor.Track80.Walsh.baseline,
    `RhoFloor.Track80.Walsh.correction,
    `RhoFloor.Track80.Walsh.parity_lock,
    `RhoFloor.Track80.Walsh.one_bit_failure,
    `RhoFloor.Track80.Strata.expansion_from_cover,
    `RhoFloor.Track80.Strata.weighted_wall,
    `RhoFloor.Track80.Strata.dictionary_count,
    `RhoFloor.Track80.maj_rank,
    `RhoFloor.Track80.five_rank,
    `RhoFloor.Track80.five_program,
    `RhoFloor.Track80.sharp_five,
    `RhoFloor.Track80.maj_linear_upper,
    `RhoFloor.Track80.maj_graded,
    `RhoFloor.Track80.maj_exact]
  let mut names := #[]
  let mut sourceCompThms := #[]
  let mut umbrellaSourceThms := #[]
  let mut genHelpers := #[]
  let mut hidden : Nat := 0
  let mut count : Nat := 0
  for m in env.header.moduleNames do
    unless m.toString.startsWith "RhoFloor.Frontier.Track80" do continue
    let some idx := env.getModuleIdx? m | throwError "Missing {m}"
    let dt := env.header.moduleData[idx.toNat]!
    unless dt.constNames.size == dt.constants.size && !dt.constNames.isEmpty do
      throwError "Incomplete module {m}"
    for i in [:dt.constNames.size] do
      let n := dt.constNames[i]!
      let ci := dt.constants[i]!
      if !isPrivateName n && ci.isTheorem then
        if (Lean.declRangeExt.find? env n).isSome then
          if m == `RhoFloor.Frontier.Track80 then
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
  unless count == 25 do throwError "Module count mismatch"
  let capstoneName := `RhoFloor.Track80.track80_master_capstone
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
    if entry.fileName.startsWith "Track80" && entry.fileName.endsWith ".lean" then
      let mod := Name.str `RhoFloor.Frontier (entry.fileName.dropEnd 5).toString
      imports := imports.push ({ module := mod, importAll := true } : Lean.Import)
  let env ← Lean.importModules imports {} (trustLevel := 0) (level := .private)
  let _ ← audit.toIO { fileName := "Audit.lean", fileMap := default } { env := env }
