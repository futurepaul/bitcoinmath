import Lean

open Lean Meta

/-- An explicit manifest, independent of the shape of the umbrella proof. -/
def components : Array Name :=
  #[`RhoFloor.Track79.weyl_eq,
    `RhoFloor.Track79.magic_gowers,
    `RhoFloor.Track79.fourth_pos,
    `RhoFloor.Track79.strict_normalization,
    `RhoFloor.Track79.pauli_normalization,
    `RhoFloor.Track79.pauli_derivative,
    `RhoFloor.Track79.u3_eighth,
    `RhoFloor.Track79.magic_log,
    `RhoFloor.Track79.mean_bound,
    `RhoFloor.Track79.sparse,
    `RhoFloor.Track79.partition_quad,
    `RhoFloor.Track79.vector_unit,
    `RhoFloor.Track79.orthogonal,
    `RhoFloor.Track79.reconstruct,
    `RhoFloor.Track79.overlap,
    `RhoFloor.Track79.stabilizer_bounds,
    `RhoFloor.Track79.Quantum.stabilizer_unit,
    `RhoFloor.Track79.Quantum.measures,
    `RhoFloor.Track79.flat_magic,
    `RhoFloor.Track79.mc_magic,
    `RhoFloor.Track79.Jump.f3_exact,
    `RhoFloor.Track79.strict_input_bound,
    `RhoFloor.Track79.Jump.double_exact,
    `RhoFloor.Track79.Jump.clifford_gap,
    `RhoFloor.Track79.Jump.clifford_jump,
    `RhoFloor.Track79.Jump.fourth_perm,
    `RhoFloor.Track79.Jump.ccz_moment,
    `RhoFloor.Track79.Jump.f3_moment,
    `RhoFloor.Track79.BinaryField.artin_weight,
    `RhoFloor.Track79.BinaryField.kloosterman_split,
    `RhoFloor.Track79.Games.chsh_local,
    `RhoFloor.Track79.Games.tsirelson_sos,
    `RhoFloor.Track79.Games.tsirelson_bound,
    `RhoFloor.Track79.Games.chsh_signal,
    `RhoFloor.Track79.Games.chsh_cost,
    `RhoFloor.Track79.Games.tsirelson_state,
    `RhoFloor.Track79.Games.square_local,
    `RhoFloor.Track79.Games.square_quantum,
    `RhoFloor.Track79.Games.square_signal,
    `RhoFloor.Track79.Games.square_cost,
    `RhoFloor.Track79.sumcheck_completeness_probability,
    `RhoFloor.Track79.sumcheck_soundness_card,
    `RhoFloor.Track79.sumcheck_soundness,
    `RhoFloor.Track79.Grass.grassmannian_upper,
    `RhoFloor.Track79.Grass.grassmannian_lower,
    `RhoFloor.Track79.Grass.gr2_degree,
    `RhoFloor.Track79.Grass.membership,
    `RhoFloor.Track79.Grass.mcsp_degree,
    `RhoFloor.Track79.Grass.cubic_image,
    `RhoFloor.Track79.Grass.serial_face,
    `RhoFloor.Track79.Grass.Boundary.cubic_boundary,
    `RhoFloor.Track79.degree_budget,
    `RhoFloor.Track79.Grass.gr2_lower,
    `RhoFloor.Track79.Grass.gr2_budget,
    `RhoFloor.Track79.Grass.mcsp_lower,
    `RhoFloor.Track79.Grass.mcsp_budget,
    `RhoFloor.Track79.Grass.gr3_lower,
    `RhoFloor.Track79.Grass.gr3_budget,
    `RhoFloor.Track79.Grass.gr3_four,
    `RhoFloor.Track79.one_iff,
    `RhoFloor.Track79.Buddy.sizes,
    `RhoFloor.Track79.Buddy.reduction,
    `RhoFloor.Track79.Buddy.certificate,
    `RhoFloor.Track79.Buddy.distinct,
    `RhoFloor.Track79.Buddy.table_reduction,
    `RhoFloor.Track79.both_children,
    `RhoFloor.Track79.trapped,
    `RhoFloor.Track79.delta_budget,
    `RhoFloor.Track79.grassmannian_trap,
    `RhoFloor.Track79.mcsp_trap,
    `RhoFloor.Track79.Cubic.koszul,
    `RhoFloor.Track79.Cubic.wedge_zero,
    `RhoFloor.Track79.Cubic.cancellation,
    `RhoFloor.Track79.Cubic.tan_four,
    `RhoFloor.Track79.Cubic.tan_wedge_rank,
    `RhoFloor.Track79.Cubic.ell_five,
    `RhoFloor.Track79.Cubic.codes,
    `RhoFloor.Track79.Cubic.support_shape,
    `RhoFloor.Track79.Cubic.arf_split]

def checkCapstone : MetaM Unit := do
  let .thmInfo cap ← getConstInfo `RhoFloor.Track79.track79_master_capstone
    | throwError "expected a theorem"
  let deps := cap.value.getUsedConstantsAsSet
  let mut rest := cap.type
  for n in components, i in [:components.size] do
    let .thmInfo th ← getConstInfo n | throwError "expected a theorem at {n}"
    unless deps.contains n do throwError "missing proof reference {n}"
    let mut goal := rest
    if i+1 < components.size then
      unless rest.isAppOfArity ``And 2 do throwError "missing conjunct at {n}"
      goal := rest.appFn!.appArg!
      rest := rest.appArg!
    let t := th.type.instantiateLevelParams th.levelParams (th.levelParams.map fun _ => Level.param `u)
    unless ← isDefEq goal t do throwError "type mismatch at {n}"
  IO.println s!"capstone isDefEq={components.size}/{components.size} direct references={components.size}"

def checkClosure (env : Environment) (roots : Array Name) : IO Unit := do
  let allowed := #[`propext,`Classical.choice,`Quot.sound]
  let mut seen : Std.HashSet Name := {}
  let mut todo := roots
  let mut found : Std.HashSet Name := {}
  while let some n := todo.back? do
    todo := todo.pop
    if seen.contains n then continue
    seen := seen.insert n
    let some c := env.find? n | throw (IO.userError s!"missing dependency {n}")
    match c with
    | .defnInfo _ | .thmInfo _ | .opaqueInfo _ | .inductInfo _ | .ctorInfo _
    | .recInfo _ | .quotInfo _ => pure ()
    | _ =>
      unless allowed.contains n do throw (IO.userError s!"unexpected assumption {n}")
      found := found.insert n
    for m in c.getUsedConstantsAsSet do
      if !seen.contains m then todo := todo.push m
  IO.println s!"roots={roots.size} closure={seen.size} assumptions={allowed.filter found.contains} violations=0"

def main : IO Unit := do
  Lean.initSearchPath (← Lean.findSysroot)
  let files ← (System.FilePath.mk "RhoFloor/Frontier").readDir
  let names := (files.map (·.fileName)).filter fun s => s.startsWith "Track79" && s.endsWith ".lean"
  if names.isEmpty then throw (IO.userError "missing sources")
  let imports : Array Import := (names.qsort (· < ·)).map fun s =>
    { module := ("RhoFloor.Frontier." ++ (s.dropEnd 5).toString).toName, importAll := true }
  let env ← Lean.importModules imports {} (trustLevel := 0) (loadExts := false) (level := .private)
  let env := env.setExporting false
  let mut roots := #[]
  let mut priv := 0
  let mut theorems := 0
  IO.println "module public private theorems declarations"
  for imp in imports do
    let some idx := env.getModuleIdx? imp.module | throw (IO.userError s!"missing {imp.module}")
    let ds := env.header.moduleData[idx]!.constants
    if ds.isEmpty then throw (IO.userError s!"empty {imp.module}")
    let mut p := 0
    let mut t := 0
    for c in ds do
      roots := roots.push c.name
      if isPrivateName c.name then p := p+1
      if let .thmInfo _ := c then t := t+1
    priv := priv+p
    theorems := theorems+t
    IO.println s!"{imp.module} {ds.size-p} {p} {t} {ds.size}"
  IO.println s!"modules={imports.size} public={roots.size-priv} private={priv} theorems={theorems} declarations={roots.size}"
  checkClosure env roots
  let _ ← checkCapstone.toIO {fileName := "Audit.lean", fileMap := default} {env}
