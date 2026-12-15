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
    | .inductInfo v => todo := todo ++ v.all.toArray ++ v.ctors.toArray
    | .ctorInfo v => todo := todo.push v.induct
    | .recInfo v =>
      todo := todo ++ v.all.toArray
      for r in v.rules do
        todo := (todo.push r.ctor) ++ r.rhs.getUsedConstants
    | .quotInfo _ => pure ()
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
    s == "inj" || s == "congr_simp" || s == "else_eq" ||
    s == "injEq" || s.startsWith "noConfusion" || s == "casesOn" ||
    s == "below" || s == "ibelow" || s == "recOn"
  | _ => false

private def audit : MetaM Unit := do
  let env := (← getEnv).setExporting false
  let expected : Array Name := #[
    `RhoFloor.Track85.Boolean.select_spec,
    `RhoFloor.Track85.Boolean.select_ok,
    `RhoFloor.Track85.Boolean.rows,
    `RhoFloor.Track85.Boolean.unique,
    `RhoFloor.Track85.Boolean.permutation,
    `RhoFloor.Track85.Boolean.counts,
    `RhoFloor.Track85.Boolean.shift_blocked,
    `RhoFloor.Track85.Deletion.order_bound,
    `RhoFloor.Track85.Deletion.expected,
    `RhoFloor.Track85.Deletion.row_order,
    `RhoFloor.Track85.Cuts.heawood_cut,
    `RhoFloor.Track85.Cuts.plane_cut,
    `RhoFloor.Track85.Cuts.tutte_cut,
    `RhoFloor.Track85.Cuts.planar_cut,
    `RhoFloor.Track85.Cuts.petersen_cut,
    `RhoFloor.Track85.Cuts.contracted_cut,
    `RhoFloor.Track85.Cuts.tripartite_cut,
    `RhoFloor.Track85.chromatic,
    `RhoFloor.Track85.tripartite_bound,
    `RhoFloor.Track85.realizes,
    `RhoFloor.Track85.trace_cut,
    `RhoFloor.Track85.view_at,
    `RhoFloor.Track85.splice,
    `RhoFloor.Track85.selected_vgrn,
    `RhoFloor.Track85.cluster_vgrn,
    `RhoFloor.Track85.cluster_states,
    `RhoFloor.Track85.contracted_bound,
    `RhoFloor.Track85.Crofton.interval,
    `RhoFloor.Track85.Crofton.threshold,
    `RhoFloor.Track85.Crofton.nonnegative,
    `RhoFloor.Track85.Crofton.hypergraph,
    `RhoFloor.Track85.Crofton.pricing,
    `RhoFloor.Track85.Crofton.rectangle,
    `RhoFloor.Track85.Cuts.marked_add,
    `RhoFloor.Track85.Cuts.size_add,
    `RhoFloor.Track85.Cuts.complement,
    `RhoFloor.Track85.Cuts.unchanged,
    `RhoFloor.Track85.Cuts.fan_size,
    `RhoFloor.Track85.Cuts.complete_size,
    `RhoFloor.Track85.Cuts.clique_size,
    `RhoFloor.Track85.Cuts.repeated,
    `RhoFloor.Track85.Cuts.perm,
    `RhoFloor.Track85.Cuts.decompose,
    `RhoFloor.Track85.Deletion.dot_check,
    `RhoFloor.Track85.Deletion.recover_unknown,
    `RhoFloor.Track85.Deletion.binary_six,
    `RhoFloor.Track85.Deletion.cycle_exact,
    `RhoFloor.Track85.Deletion.rank_six,
    `RhoFloor.Track85.Deletion.index_bound,
    `RhoFloor.Track85.Deletion.deletion_index,
    `RhoFloor.Track85.Deletion.deletion_mais,
    `RhoFloor.Track85.Cuts.design_cut,
    `RhoFloor.Track85.Bottleneck.amounts,
    `RhoFloor.Track85.Bottleneck.flow,
    `RhoFloor.Track85.Bottleneck.separation,
    `RhoFloor.Track85.Bottleneck.column_only,
    `RhoFloor.Track85.heawood_bound,
    `RhoFloor.Track85.Cuts.incidence_cut,
    `RhoFloor.Track85.Kinser.identity,
    `RhoFloor.Track85.Kinser.saturation,
    `RhoFloor.Track85.Kinser.ratio,
    `RhoFloor.Track85.Kinser.polymatroid,
    `RhoFloor.Track85.Kinser.decay,
    `RhoFloor.Track85.Kinser.linear,
    `RhoFloor.Track85.disagreement_kernel,
    `RhoFloor.Track85.bundle_identity,
    `RhoFloor.Track85.bundle_bound,
    `RhoFloor.Track85.cut_markov,
    `RhoFloor.Track85.full_rank,
    `RhoFloor.Track85.Board.silent,
    `RhoFloor.Track85.Board.lower,
    `RhoFloor.Track85.Board.merge,
    `RhoFloor.Track85.Board.independent,
    `RhoFloor.Track85.Board.supply,
    `RhoFloor.Track85.Wall.track76,
    `RhoFloor.Track85.Wall.value_link,
    `RhoFloor.Track85.Wall.fourteen,
    `RhoFloor.Track85.Wall.universal,
    `RhoFloor.Track85.Wall.ceiling,
    `RhoFloor.Track85.Wall.ratio,
    `RhoFloor.Track85.Wall.sharp,
    `RhoFloor.Track85.Wall.decay,
    `RhoFloor.Track85.Boolean.conjunctions,
    `RhoFloor.Track85.Boolean.all_permutations,
    `RhoFloor.Track85.Boolean.unrestricted_count,
    `RhoFloor.Track85.Board.total,
    `RhoFloor.Track85.Board.boundary_card,
    `RhoFloor.Track85.Board.local_bound,
    `RhoFloor.Track85.Board.partition,
    `RhoFloor.Track85.petersen_bound,
    `RhoFloor.Track85.planar_bound,
    `RhoFloor.Track85.plane_bound,
    `RhoFloor.Track85.Bottleneck.acyclic,
    `RhoFloor.Track85.Bottleneck.one_pass,
    `RhoFloor.Track85.Bottleneck.recover,
    `RhoFloor.Track85.Bottleneck.directed_upper,
    `RhoFloor.Track85.Bottleneck.directed_exact,
    `RhoFloor.Track85.Bottleneck.undirected,
    `RhoFloor.Track85.heawood_rate,
    `RhoFloor.Track85.plane_rate,
    `RhoFloor.Track85.tutte_rate,
    `RhoFloor.Track85.petersen_rate,
    `RhoFloor.Track85.contracted_rate,
    `RhoFloor.Track85.planar_rate,
    `RhoFloor.Track85.tripartite_rate,
    `RhoFloor.Track85.chain,
    `RhoFloor.Track85.tripartite_attains,
    `RhoFloor.Track85.planar_attains,
    `RhoFloor.Track85.petersen_attains,
    `RhoFloor.Track85.contracted_attains,
    `RhoFloor.Track85.Board.rows,
    `RhoFloor.Track85.Board.common,
    `RhoFloor.Track85.tutte_bound,
    `RhoFloor.Track85.Window.circuit,
    `RhoFloor.Track85.Window.global,
    `RhoFloor.Track85.Window.ceiling,
    `RhoFloor.Track85.Window.tensor]
  let mut names := #[]
  let mut distinctNames : Std.HashSet Name := {}
  let mut sourceDefs := #[]
  let mut sourceCompThms := #[]
  let mut umbrellaSourceThms := #[]
  let mut genHelpers := #[]
  let mut hidden : Nat := 0
  let mut count : Nat := 0
  for m in env.header.moduleNames do
    unless m.toString.startsWith "RhoFloor.Frontier.Track85" do continue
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
          if m == `RhoFloor.Frontier.Track85 then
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
  unless count == 30 do throwError "Module count mismatch"
  let capstoneName := `RhoFloor.Track85.track85_master_capstone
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
  -- Kernel-authoritative reachability of every public and private source def/abbrev from capstone.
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
    if entry.fileName.startsWith "Track85" && entry.fileName.endsWith ".lean" then
      let mod := Name.str `RhoFloor.Frontier (entry.fileName.dropEnd 5).toString
      imports := imports.push ({ module := mod, importAll := true } : Lean.Import)
  let env ← Lean.importModules imports {} (trustLevel := 0) (level := .private)
  let _ ← audit.toIO { fileName := "Audit.lean", fileMap := default } { env := env }
