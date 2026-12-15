import Lean

/-! Independent executable. Read all bodies, including private declarations.
Check both the conjunct types and their proof constants against a fixed manifest. -/
open Lean

def components : Array Name :=
  #[`ERHBridge.eqOn_compl_one,
    `ERHBridge.oai_iff_fc,
    `ERHBridge.fc_of_alpoge,
    `ERHBridge.fc_of_cm,
    `ERHBridge.fc_of_cm_totallyReal,
    `ERHBridge.fc_of_cm_cm,
    `ERHBridge.green93_of_fc,
    `RhoFloor.Frontier.Track78.order_discr,
    `RhoFloor.Frontier.Track78.fundamental_discr,
    `RhoFloor.Frontier.Track78.root_sq,
    `RhoFloor.Frontier.Track78.real_places,
    `RhoFloor.Frontier.Track78.complex_places,
    `RhoFloor.Frontier.Track78.regulator_one,
    `RhoFloor.Frontier.Track78.order_unit,
    `RhoFloor.Frontier.Track78.torsion_two,
    `RhoFloor.Frontier.Track78.field_discr,
    `RhoFloor.Frontier.Track78.residue_formula,
    `RhoFloor.Frontier.Track78.value_at_one,
    `RhoFloor.Frontier.Track78.erh_continuation,
    `RhoFloor.Frontier.Track78.p521_fundamental,
    `RhoFloor.Frontier.Track78.p521_invariants,
    `RhoFloor.Frontier.Track78.p521_continuation,
    `RhoFloor.Frontier.Track78.dilate_injective,
    `RhoFloor.Frontier.Track78.dilate_surjective,
    `RhoFloor.Frontier.Track78.dilate_mem,
    `RhoFloor.Frontier.Track78.digit_le,
    `RhoFloor.Frontier.Track78.dilate_bound,
    `RhoFloor.Frontier.Track78.finite_points,
    `RhoFloor.Frontier.Track78.points_sandwich,
    `RhoFloor.Frontier.Track78.mixed_inj,
    `RhoFloor.Frontier.Track78.mixed_norm,
    `RhoFloor.Frontier.Track78.omega_bound,
    `RhoFloor.Frontier.Track78.mixed_mem,
    `RhoFloor.Frontier.Track78.class_principal,
    `RhoFloor.Frontier.Track78.point_count,
    `RhoFloor.Frontier.Track78.sqrt_ge,
    `RhoFloor.Frontier.Track78.main_pos,
    `RhoFloor.Frontier.Track78.class_limit,
    `RhoFloor.Frontier.Track78.lattice_density,
    `RhoFloor.Frontier.Track78.small_ideal,
    `RhoFloor.Frontier.Track78.class_discrepancy,
    `RhoFloor.Frontier.Track78.transform_analytic,
    `RhoFloor.Frontier.Track78.transform_integrable,
    `RhoFloor.Frontier.Track78.transform_bound,
    `RhoFloor.Frontier.Track78.regular_eq,
    `RhoFloor.Frontier.Track78.coeffs_sum,
    `RhoFloor.Frontier.Track78.coeffs_bigO,
    `RhoFloor.Frontier.Track78.sum_classes,
    `RhoFloor.Frontier.Track78.norm_remainder,
    `RhoFloor.Frontier.Track78.zeta_series,
    `RhoFloor.Frontier.Track78.zeta_ge_one,
    `RhoFloor.Frontier.Track78.continuation_eq,
    `RhoFloor.Frontier.Track78.disc_log,
    `RhoFloor.Frontier.Track78.disc_growth,
    `RhoFloor.Frontier.Track78.height_bound,
    `RhoFloor.Frontier.Track78.sample_lower,
    `RhoFloor.Frontier.Track78.residue_lower,
    `RhoFloor.Frontier.Track78.class_lower,
    `RhoFloor.Frontier.Track78.p521_size,
    `RhoFloor.Frontier.Track78.p521_class_gt_247,
    `RhoFloor.Frontier.Track78.wt_sum,
    `RhoFloor.Frontier.Track78.wt_eq,
    `RhoFloor.Frontier.Track78.wt_mul,
    `RhoFloor.Frontier.Track78.sift_le,
    `RhoFloor.Frontier.Track78.euler_limit,
    `RhoFloor.Frontier.Track78.zero_U,
    `RhoFloor.Frontier.Track78.positive_tsum,
    `RhoFloor.Frontier.Track78.norm_prime,
    `RhoFloor.Frontier.Track78.wt_le,
    `RhoFloor.Frontier.Track78.positive_part,
    `RhoFloor.Frontier.Track78.major_sum,
    `RhoFloor.Frontier.Track78.part_le,
    `RhoFloor.Frontier.Track78.primeLog_le,
    `RhoFloor.Frontier.Track78.major_summable,
    `RhoFloor.Frontier.Track78.positive_eLog,
    `RhoFloor.Frontier.Track78.exp_eLog,
    `RhoFloor.Frontier.Track78.cauchy_average,
    `RhoFloor.Frontier.Track78.cauchy_upper,
    `RhoFloor.Frontier.Track78.coefficient_lower,
    `RhoFloor.Frontier.Track78.initial_bound,
    `RhoFloor.Frontier.Track78.taylor_lower,
    `RhoFloor.Frontier.Track78.residue_cutoff,
    `RhoFloor.Frontier.Track78.p521_log_bound,
    `RhoFloor.Frontier.Track78.p521_class_gt_254,
    `RhoFloor.Frontier.Track78.littlewood_residue,
    `RhoFloor.Frontier.Track78.littlewood_class,
    `RhoFloor.Frontier.Track78.littlewood_class_large,
    `RhoFloor.Frontier.Track78.p521_littlewood,
    `RhoFloor.Frontier.Track78.p521_crater_gt_254,
    `RhoFloor.Frontier.Track78.odd_det_rank,
    `RhoFloor.Frontier.Track78.invertible_minor,
    `RhoFloor.Frontier.Track78.modZ_rank,
    `RhoFloor.Frontier.Track78.rank01,
    `RhoFloor.Frontier.Track78.rank03,
    `RhoFloor.Frontier.Track78.rank02,
    `RhoFloor.Frontier.Track78.crossing_ranks,
    `RhoFloor.Frontier.Track78.crossingBits_iff,
    `RhoFloor.Frontier.Track78.depth_two,
    `RhoFloor.Frontier.Track78.crossing_upper,
    `RhoFloor.Frontier.Track78.firstHalf_card,
    `RhoFloor.Frontier.Track78.crossing_coefficient,
    `RhoFloor.Frontier.Track78.exact_mc,
    `RhoFloor.Frontier.Track78.abc_vacuous,
    `RhoFloor.Frontier.Track78.subfield_obstruction,
    `RhoFloor.Frontier.Track78.exponent_fails,
    `RhoFloor.Frontier.Track78.no_uniform_exponent,
    `RhoFloor.Frontier.Track78.nonzero_saturation,
    `RhoFloor.Frontier.Track78.scale_bound,
    `RhoFloor.Frontier.Track78.scale_equality,
    `RhoFloor.Frontier.Track78.prime_gap_calibration]

def checkCap : MetaM Unit := do
  let env ← getEnv
  let some (.thmInfo cap) := env.find? `RhoFloor.Frontier.Track78.track78_master_capstone
    | throwError "missing capstone"
  let mut todo := #[(cap.type, cap.value)]
  let mut i : Nat := 0
  while !todo.isEmpty do
    let (t, v) := todo.back!
    todo := todo.pop
    if v.isAppOfArity ``And.intro 4 then
      unless t.isAppOfArity ``And 2 do throwError "malformed conjunction"
      todo := todo.push (t.appArg!, v.appArg!)
      todo := todo.push (t.appFn!.appArg!, v.appFn!.appArg!)
    else
      let .const n ls := v | throwError "nonconstant component {i}"
      unless components[i]? == some n do throwError "unexpected component {n} at {i}"
      let some ci := env.find? n | throwError "missing {n}"
      unless ci.isTheorem && (← Meta.isDefEq t (ci.instantiateTypeLevelParams ls)) do
        throwError "type mismatch for {n}"
      i := i+1
  unless i == components.size && components.toList.eraseDups.length == i do
    throwError "component count mismatch"
  IO.println s!"isDefEq {i}/{components.size}, all proof constants matched"

def checkClosure (env : Environment) (roots : Array Name) : IO Unit := do
  let mut todo := roots
  let mut seen : NameSet := {}
  let mut found : NameSet := {}
  while !todo.isEmpty do
    let n := todo.back!
    todo := todo.pop
    if seen.contains n then continue
    seen := seen.insert n
    let some ci := env.find? n | throw (IO.userError s!"unresolved {n}")
    match ci with
    | .defnInfo _ | .thmInfo _ | .opaqueInfo _ | .quotInfo _ | .inductInfo _ |
      .ctorInfo _ | .recInfo _ => pure ()
    | _ =>
      unless [`propext, `Classical.choice, `Quot.sound].contains n do
        throw (IO.userError s!"unapproved dependency {n}")
      found := found.insert n
    for dep in ci.getUsedConstantsAsSet do
      if !seen.contains dep then todo := todo.push dep
  IO.println s!"closure {seen.size}, assumptions {found.toList}, violations 0"

def main : IO Unit := do
  initSearchPath (← findSysroot)
  let modules := #[`RhoFloor.Frontier.Track78ERH,
    `RhoFloor.Frontier.Track78Field,
    `RhoFloor.Frontier.Track78P521,
    `RhoFloor.Frontier.Track78Lattice,
    `RhoFloor.Frontier.Track78IdealClass,
    `RhoFloor.Frontier.Track78Estimate,
    `RhoFloor.Frontier.Track78Mellin,
    `RhoFloor.Frontier.Track78Zeta,
    `RhoFloor.Frontier.Track78Harnack,
    `RhoFloor.Frontier.Track78Bound,
    `RhoFloor.Frontier.Track78Euler,
    `RhoFloor.Frontier.Track78Positive,
    `RhoFloor.Frontier.Track78Caratheodory,
    `RhoFloor.Frontier.Track78Taylor,
    `RhoFloor.Frontier.Track78Cutoff,
    `RhoFloor.Frontier.Track78Littlewood,
    `RhoFloor.Frontier.Track78Rank,
    `RhoFloor.Frontier.Track78Crossing,
    `RhoFloor.Frontier.Track78Complexity,
    `RhoFloor.Frontier.Track78Calibration,
    `RhoFloor.Frontier.Track78]
  let imports : Array Import := modules.map fun m => {module := m, importAll := true}
  let env ← importModules imports {} (trustLevel := 0) (loadExts := false) (level := .private)
  let env := env.setExporting false
  let mut roots : Array Name := #[]
  let mut privateCount := 0
  let mut thms := 0
  IO.println "module public private theorems"
  for m in env.header.moduleNames do
    if !(toString m).startsWith "RhoFloor.Frontier.Track78" then continue
    unless modules.contains m do throw (IO.userError s!"unlisted module {m}")
    let some idx := env.getModuleIdx? m | throw (IO.userError s!"missing {m}")
    let data := env.header.moduleData[idx]!
    unless data.constNames.size == data.constants.size do throw (IO.userError "length mismatch")
    let mut p := 0
    let mut t := 0
    for n in data.constNames, ci in data.constants do
      unless n == ci.name do throw (IO.userError "name mismatch")
      if isPrivateName n then p := p+1
      if ci.isTheorem then t := t+1
      roots := roots.push n
    privateCount := privateCount + p
    thms := thms + t
    IO.println s!"{m} {data.constants.size-p} {p} {t}"
  IO.println s!"modules {modules.size}, declarations {roots.size}, public {roots.size-privateCount}, private {privateCount}, theorems {thms}"
  checkClosure env roots
  let _ ← checkCap.toIO {fileName := "Audit.lean", fileMap := default} {env := env}
