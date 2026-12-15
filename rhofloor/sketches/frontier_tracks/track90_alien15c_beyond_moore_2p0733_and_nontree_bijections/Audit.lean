import Lean
import RhoFloor.Frontier.Track90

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

private def cap := `RhoFloor.Track90.track90_master_capstone
private def umbrella := `RhoFloor.Frontier.Track90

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
    let some ci := consts.find? n | throw (IO.userError s!"Missing declaration {n}")
    if root == `main then
      match ci with
      | .defnInfo _ =>
        unless seen.contains n do throw (IO.userError s!"Unreachable definition {n}")
      | .thmInfo _ | .opaqueInfo _ =>
        unless seen.contains n do throw (IO.userError s!"Unreachable declaration {n}")
      | _ => throw (IO.userError s!"Unexpected declaration {n}")
    let .defnInfo _ := ci | continue
    if (env.getProjectionFnInfo? n).isSome || (declRangeExt.find? env n).isNone then continue
    unless seen.contains n do throw (IO.userError s!"Unreachable definition {n}")
    count := count + 1
  let want := if root == cap then 99 else 9
  unless count == want do throw (IO.userError s!"Expected {want} definitions from {root}, got {count}")
  IO.println s!"PASS {count} ranged definitions reachable from {root}"

private def counts : Array (Name × Nat × Nat × Nat × Nat × Nat × Nat × Nat) := #[
  (`RhoFloor.Frontier.Track90, 1, 0, 1, 1, 0, 1, 0),
  (`RhoFloor.Frontier.Track90Bridge, 20, 16, 36, 5, 5, 14, 16),
  (`RhoFloor.Frontier.Track90Capacity, 5, 80, 85, 5, 46, 5, 80),
  (`RhoFloor.Frontier.Track90Ceilings, 4, 36, 40, 3, 20, 3, 36),
  (`RhoFloor.Frontier.Track90Charges, 5, 10, 15, 4, 1, 4, 10),
  (`RhoFloor.Frontier.Track90Code, 15, 15, 30, 10, 1, 12, 15),
  (`RhoFloor.Frontier.Track90Cosets, 21, 22, 43, 3, 11, 6, 22),
  (`RhoFloor.Frontier.Track90Cube, 12, 11, 23, 4, 4, 5, 11),
  (`RhoFloor.Frontier.Track90Directions, 12, 5, 17, 2, 2, 3, 5),
  (`RhoFloor.Frontier.Track90Filtration, 3, 4, 7, 2, 1, 3, 4),
  (`RhoFloor.Frontier.Track90Forward, 16, 17, 33, 6, 1, 8, 17),
  (`RhoFloor.Frontier.Track90Four, 3, 10, 13, 2, 3, 3, 10),
  (`RhoFloor.Frontier.Track90Graph, 12, 20, 32, 5, 4, 7, 20),
  (`RhoFloor.Frontier.Track90Inverse, 9, 17, 26, 3, 6, 8, 17),
  (`RhoFloor.Frontier.Track90Layout, 9, 5, 14, 2, 2, 6, 4),
  (`RhoFloor.Frontier.Track90Limit, 1, 5, 6, 1, 1, 1, 5),
  (`RhoFloor.Frontier.Track90Log, 13, 10, 23, 2, 1, 5, 10),
  (`RhoFloor.Frontier.Track90Moore, 20, 12, 32, 4, 3, 15, 12),
  (`RhoFloor.Frontier.Track90Packing, 15, 9, 24, 12, 0, 14, 9),
  (`RhoFloor.Frontier.Track90Parity, 4, 33, 37, 1, 16, 1, 33),
  (`RhoFloor.Frontier.Track90Quotient, 18, 7, 25, 8, 1, 15, 7),
  (`RhoFloor.Frontier.Track90Rank, 5, 4, 9, 2, 1, 4, 4),
  (`RhoFloor.Frontier.Track90Rates, 8, 9, 17, 4, 0, 5, 9),
  (`RhoFloor.Frontier.Track90Ring, 16, 2, 18, 4, 1, 10, 2),
  (`RhoFloor.Frontier.Track90Rows, 14, 17, 31, 3, 4, 6, 17),
  (`RhoFloor.Frontier.Track90Selector, 5, 12, 17, 3, 2, 4, 12),
  (`RhoFloor.Frontier.Track90Shear, 4, 7, 11, 2, 3, 2, 7),
  (`RhoFloor.Frontier.Track90Small, 13, 11, 24, 8, 0, 11, 11),
  (`RhoFloor.Frontier.Track90Tables, 34, 5, 39, 13, 0, 18, 5),
  (`RhoFloor.Frontier.Track90Window, 9, 13, 22, 2, 3, 5, 13)]

private def audit (mods : Array Name) : MetaM Unit := do
  let env := (← getEnv).setExporting false
  let mut roots : Array Name := #[]
  let mut distinctNames : Std.HashSet Name := {}
  let mut repeats : Std.HashMap Name Nat := {}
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
      if let .opaqueInfo _ := ci then throwError "Unexpected opaque declaration {n}"
      let some canonical := consts.find? n | throwError "Missing kernel name {n}"
      unless ci.type == canonical.type && ci.value? true == canonical.value? true do
        throwError "Conflicting kernel declaration {n}"
      if distinctNames.contains n then
        repeats := repeats.insert n (repeats.getD n 1 + 1)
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
    unless counts.contains (m,total-num,num,total,pub,priv,pub+gen,hiddenInfo) do
      throwError "Declaration inventory mismatch for {m}"
    unless (Std.HashSet.ofArray data.constNames).size == total do
      throwError "Duplicate kernel name inside {m}"
    roots := roots ++ data.constNames
    hidden := hidden + num
    hiddenThms := hiddenThms + priv
    helpers := helpers + gen
    IO.println s!"{m} {total-num} {num} {total} {pub} {priv} {pub+gen} {hiddenInfo}"
  unless mods.size == counts.size && counts.size == 30 && roots.size == 750 &&
      hidden == 424 && distinctNames.size == 749 && repeats.size == 1 do
    throwError "Unexpected distinct kernel name count or totals"
  unless capSeen && expected.size == 125 do throwError "Unexpected component count"
  for m in env.header.moduleNames do
    if m.toString.startsWith umbrella.toString && !mods.contains m then
      throwError "Imported module outside inventory {m}"
  IO.println s!"PASS {mods.size} modules {roots.size} entries {roots.size-hidden} public {hidden} private, {distinctNames.size} distinct kernel names"
  for n in repeats.keysArray.qsort Name.lt do
    IO.println s!"Repeated {n} ×{repeats.getD n 0} with identical types and bodies"
  IO.println s!"PASS {expected.size} source components + 1 capstone, {hiddenThms} private source theorems, {helpers} public helpers"
  leaves expected
  usedDefinitions env distinctNames cap
  dependencies env roots

def main : IO Unit := do
  Lean.initSearchPath (← Lean.findSysroot)
  let mut mods := #[]
  for entry in ← System.FilePath.readDir "RhoFloor/Frontier" do
    if entry.fileName.startsWith "Track90" && entry.fileName.endsWith ".lean" then
      mods := mods.push (Name.str `RhoFloor.Frontier (entry.fileName.dropEnd 5).toString)
  mods := mods.qsort fun a b => a.toString < b.toString
  let imports := mods.map fun m => ({ module := m, importAll := true } : Lean.Import)
  let env ← Lean.importModules imports {} (trustLevel := 0) (level := .private)
  let _ ← (audit mods).toIO { fileName := "Audit.lean", fileMap := default } { env := env }

-- Check the standalone program in the elaborator environment before --run imports the library.
run_cmd do
  -- Lean locates the keyword. Consume the do sequence starting exactly
  -- at its tail. Neither an exit command nor another declaration is EOF.
  let some pos := (← getRef).getTailPos? | throwError "Missing audit position"
  let input := Parser.mkInputContext (← getFileMap).source (← getFileName)
  let env ← getEnv
  let ctx : Parser.ParserModuleContext := { env, options := ← getOptions }
  let p := Parser.andthenFn Parser.whitespace Parser.Term.doSeq.fn
  let state := p.run input ctx (Parser.getTokenTable env)
    { cache := Parser.initCacheForInput input.inputString, pos }
  unless !state.hasError && state.recoveredErrors.isEmpty && input.atEnd state.pos do
    throwError "Audit must be the final command"
  let (last, _, errors) := Parser.parseCommand input ctx { pos := state.pos } {}
  unless last.isOfKind ``Parser.Command.eoi && !errors.hasErrors do
    throwError "Expected end of input"
  -- Use the ordinary import environment for notation and the same printer options as #check.
  let brief ← IO.FS.readFile "sketches/frontier_tracks/track90_alien15c_beyond_moore_2p0733_and_nontree_bijections/BRIEF.md"
  let [queries, output] := brief.splitOn "\n```text\n" | throwError "Missing signature block"
  let names := (queries.splitOn "\n#check @").tail.map fun s => (s.takeWhile (· != '\n')).toString.toName
  unless names.length == 126 && names.getLast? == some cap &&
      (Std.HashSet.ofList names).size == 126 do throwError "Bad signature list"
  liftTermElabM do
    withOptions (fun o => ((o.set `format.width 220).set `format.indent 0).set
        `pp.deepTerms true |>.set `pp.proofs true |>.set `pp.maxSteps 10000000) do
      let mut rest := output.toSlice
      for n in names do
        let e ← mkConstWithLevelParams n
        let msg ← addMessageContextFull m!"{e} : {← inferType e}"
        let line := (← msg.toString) ++ "\n"
        unless rest.startsWith line do throwError "Signature mismatch {n}"
        rest := rest.drop line.length
      unless rest == "```\n".toSlice do throwError "Extra signature text"
  IO.println "PASS exact printed signatures for 125 components and capstone"
  let locals := env.checked.get.constants.map₂.toList.map Prod.fst
  usedDefinitions env (Std.HashSet.ofList locals) `main
