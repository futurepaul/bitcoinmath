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
    | .recInfo v =>
      for r in v.rules do todo := todo ++ r.rhs.getUsedConstants
    | .ctorInfo _ | .quotInfo _ => pure ()
    | _ =>
      unless #[`propext,`Classical.choice,`Quot.sound].contains n do
        throw (IO.userError s!"Unapproved dependency {n}")
      base := base.push n
  unless base.size == 3 do throw (IO.userError "Missing standard assumption")
  IO.println s!"Closure {seen.size} constants, assumptions {base.qsort Name.lt}"

private def isGeneratedHelper (n : Name) : Bool :=
  match n with
  | .str _ s =>
    s.startsWith "eq_" || s.startsWith "_proof_" || s.startsWith "_simp_" ||
    s == "sizeOf_spec" || s == "ofNat_ctorIdx" || s == "brecOn" ||
    s == "injEq" || s.startsWith "noConfusion" || s == "casesOn" ||
    s == "below" || s == "ibelow" || s == "recOn" || s == "inj" ||
    (s == "else_eq" && n.toString.contains "._sparseCasesOn_") || s == "congr_simp" || s.startsWith "_abel_" || s == "eq"
  | _ => false

private def cap := `RhoFloor.Track91.track91_master_capstone
private def umbrella := `RhoFloor.Frontier.Track91

private def leaves (expected : Std.HashSet Name) : MetaM Unit := do
  let info ← getConstInfo cap
  let some body := info.value? true | throwError "No capstone body"
  let mut todo := #[(info.type, body)]
  let mut seen : Std.HashSet Name := {}
  while !todo.isEmpty do
    let (ty,pf) := todo.back!
    todo := todo.pop
    if pf.isAppOfArity ``And.intro 4 then
      unless ty.isAppOfArity ``And 2 do throwError "Malformed conjunction"
      todo := todo.push (ty.appFn!.appArg!,pf.appFn!.appArg!)
      todo := todo.push (ty.appArg!,pf.appArg!)
    else
      let .const n _ := pf | throwError "Expected direct proof constant"
      unless expected.contains n do throwError "Unexpected proof {n}"
      if seen.contains n then throwError "Duplicate proof {n}"
      let wanted ← inferType (← mkConstWithFreshMVarLevels n)
      unless ← Meta.isDefEq ty wanted do throwError "Type mismatch {n}"
      unless pf.isConstOf n do throwError "Wrong proof {n}"
      seen := seen.insert n
  for n in expected do
    unless seen.contains n do throwError "Missing proof {n}"
  unless seen.size == expected.size do throwError "Coverage mismatch"
  IO.println s!"PASS direct proof constants and isDefEq {seen.size}/{expected.size}"

/-- Follow kernel types and bodies, including generated intermediates and private proofs.
Imported constants outside the pool cannot depend on declarations in these modules. -/
private def usedDefinitions (env : Environment) (pool : Std.HashSet Name) (root : Name) :
    IO Unit := do
  let consts := env.checked.get.constants
  let mut todo := #[root]
  let mut seen : Std.HashSet Name := {}
  while !todo.isEmpty do
    let n := todo.back!
    todo := todo.pop
    if seen.contains n || !pool.contains n then continue
    seen := seen.insert n
    let some ci := consts.find? n | throw (IO.userError s!"Missing constant {n}")
    todo := todo ++ ci.type.getUsedConstants
    if let some v := ci.value? true then todo := todo ++ v.getUsedConstants
  let mut count := 0
  for n in pool do
    let some (.defnInfo _) := consts.find? n | continue
    if (declRangeExt.find? env n).isNone then continue
    unless seen.contains n do throw (IO.userError s!"Unreachable definition {n}")
    count := count + 1
  let expected := if root == `main then 9 else 95
  unless count == expected do throw (IO.userError s!"Ranged definition count {count} for {root}")
  IO.println s!"PASS {count} ranged definitions reachable from {root}"

-- Freeze public, private, total, source theorem and kernel theorem counts separately.
private def ledger : Array (Name × Array Nat) := #[
    (`RhoFloor.Frontier.Track91, #[1, 0, 1, 1, 0, 1, 0]),
    (`RhoFloor.Frontier.Track91Blocks, #[34, 1, 35, 13, 0, 22, 1]),
    (`RhoFloor.Frontier.Track91Borrow, #[22, 18, 40, 6, 4, 13, 15]),
    (`RhoFloor.Frontier.Track91Budgets, #[14, 13, 27, 5, 4, 10, 13]),
    (`RhoFloor.Frontier.Track91Copies, #[5, 0, 5, 5, 0, 5, 0]),
    (`RhoFloor.Frontier.Track91Dual, #[13, 13, 26, 5, 3, 9, 13]),
    (`RhoFloor.Frontier.Track91Fourier, #[23, 10, 33, 12, 2, 18, 10]),
    (`RhoFloor.Frontier.Track91Gates, #[36, 3, 39, 11, 1, 12, 3]),
    (`RhoFloor.Frontier.Track91History, #[3, 8, 11, 3, 1, 3, 8]),
    (`RhoFloor.Frontier.Track91Masks, #[49, 7, 56, 17, 1, 31, 5]),
    (`RhoFloor.Frontier.Track91Packing, #[20, 7, 27, 7, 1, 10, 7]),
    (`RhoFloor.Frontier.Track91Plant, #[11, 9, 20, 7, 3, 8, 8]),
    (`RhoFloor.Frontier.Track91Prices, #[4, 1, 5, 2, 1, 2, 1]),
    (`RhoFloor.Frontier.Track91Rank, #[12, 4, 16, 11, 0, 12, 4]),
    (`RhoFloor.Frontier.Track91SlotRank, #[9, 18, 27, 3, 0, 6, 18]),
    (`RhoFloor.Frontier.Track91Spatial, #[54, 8, 62, 19, 0, 34, 5]),
    (`RhoFloor.Frontier.Track91Substitution, #[10, 3, 13, 8, 0, 9, 3]),
    (`RhoFloor.Frontier.Track91Trace, #[5, 4, 9, 2, 4, 2, 4]),
    (`RhoFloor.Frontier.Track91Unequal, #[3, 6, 9, 2, 4, 3, 6])]

private def audit (mods : Array Name) : MetaM Unit := do
  let env := (← getEnv).setExporting false
  let mut roots : Array Name := #[]
  let mut distinctNames : Std.HashSet Name := {}
  unless mods == ledger.map Prod.fst do throwError "Module ledger mismatch"
  let consts := env.checked.get.constants
  let mut expected : Std.HashSet Name := {}
  let mut hidden := 0
  let mut helpers := 0
  let mut hiddenThms := 0
  let mut capSeen := false
  IO.println "Module public private total publicSource privateSource publicThmInfo privateThmInfo"
  for m in mods do
    let some idx := env.getModuleIdx? m | throwError "Missing {m}"
    let data := env.header.moduleData[idx.toNat]!
    unless data.constNames.size == data.constants.size && !data.constNames.isEmpty do
      throwError "Incomplete module {m}"
    let mut pub := 0
    let mut priv := 0
    let mut gen := 0
    let mut hiddenInfo := 0
    for i in [:data.constNames.size] do
      let n := data.constNames[i]!
      let ci := data.constants[i]!
      let some canonical := consts.find? n | throwError "Missing kernel name {n}"
      unless ci.type == canonical.type && ci.value? true == canonical.value? true do
        throwError "Conflicting kernel declaration {n}"
      unless n == ci.name && !distinctNames.contains n do throwError "Duplicate or mislabeled {n}"
      distinctNames := distinctNames.insert n
      let .thmInfo _ := ci | continue
      let source := (Lean.declRangeExt.find? env n).isSome
      if isPrivateName n then
        hiddenInfo := hiddenInfo + 1
        if source then priv := priv + 1
      else if source && (env.getProjectionFnInfo? n).isSome then
        gen := gen + 1
      else if source then
        pub := pub + 1
        if m == umbrella then
          unless n == cap && !capSeen do throwError "Extra umbrella theorem {n}"
          capSeen := true
        else
          if expected.contains n then throwError "Duplicate source declaration {n}"
          expected := expected.insert n
      else
        unless isGeneratedHelper n do throwError "Unclassified public theorem {n}"
        gen := gen + 1
    let total := data.constNames.size
    let num := (data.constNames.filter isPrivateName).size
    unless ledger.contains (m, #[total-num,num,total,pub,priv,pub+gen,hiddenInfo]) do
      throwError "Module inventory mismatch in {m}"
    roots := roots ++ data.constNames
    hidden := hidden + num
    hiddenThms := hiddenThms + priv
    helpers := helpers + gen
    IO.println s!"{m} {total-num} {num} {total} {pub} {priv} {pub+gen} {hiddenInfo}"
  unless capSeen && expected.size == 138 do throwError "Unexpected component count"
  for m in env.header.moduleNames do
    if m.toString.startsWith umbrella.toString && !mods.contains m then
      throwError "Imported module outside inventory {m}"
  IO.println s!"PASS {mods.size} modules {roots.size} entries {roots.size-hidden} public {hidden} private, {distinctNames.size} distinct kernel names"
  unless roots.size == 461 && distinctNames.size == 461 do throwError "Kernel inventory mismatch"
  IO.println s!"PASS {expected.size} source components + 1 capstone, {hiddenThms} private source theorems, {helpers} public helpers"
  leaves expected
  usedDefinitions env distinctNames cap
  dependencies env roots

def main : IO Unit := do
  Lean.initSearchPath (← Lean.findSysroot)
  let mut mods := #[]
  for entry in ← System.FilePath.readDir "RhoFloor/Frontier" do
    if entry.fileName.startsWith "Track91" && entry.fileName.endsWith ".lean" then
      mods := mods.push (Name.str `RhoFloor.Frontier (entry.fileName.dropEnd 5).toString)
  mods := mods.qsort fun a b => a.toString < b.toString
  let imports := mods.map fun m => ({ module := m, importAll := true } : Lean.Import)
  let env ← Lean.importModules imports {} (trustLevel := 0) (level := .private)
  let _ ← (audit mods).toIO { fileName := "Audit.lean", fileMap := default } { env := env }

-- Check the standalone program in the elaborator environment before --run imports the library.
run_cmd do
  -- The elaborator reference covers only the keyword. Reparse this command to include
  -- its body and trailing comments, then require the parser to have exhausted the file.
  let some pos := (← getRef).getPos? | throwError "Missing audit position"
  let some tailPos := (← getRef).getTailPos? | throwError "No end of keyword"
  let source := (← getFileMap).source
  let rest := tailPos.extract source source.rawEndPos
  let .ok _ := Parser.runParserCategory (← getEnv) `term rest (← getFileName)
    | throwError "Only the final check term may follow the keyword"
  let input := Parser.mkInputContext source (← getFileName)
  let (_, state, errors) := Parser.parseCommand input { env := ← getEnv, options := ← getOptions } { pos } {}
  unless !errors.hasErrors && input.atEnd state.pos do
    throwError "Audit must be the final command"
  let env ← getEnv
  let locals := env.checked.get.constants.map₂.toList.map Prod.fst
  usedDefinitions env (Std.HashSet.ofList locals) `main
