import Lean
import RhoFloor.Frontier.Track93

open Lean Meta Elab Command
open RhoFloor.Track93 RhoFloor.Track67

private def cap := `RhoFloor.Track93.track93_master_capstone

/-- Each pin pairs the character count of one BRIEF entry with a digest of that entry
and the full constructor representation of its kernel declaration type. This includes
universes, implicit arguments, binder annotations and coercions. Both environments
check the pairs in proof order. Only the elaborator has the notation extensions
needed to independently regenerate the human-readable rendering. -/
private def signatures (render : Bool) : MetaM Unit := do
  let opts := (← getOptions).setBool `pp.deepTerms true
  withOptions (fun _ => opts.set `pp.maxSteps 500000) do
    let brief ← IO.FS.readFile "sketches/frontier_tracks/track93_leap16e_blind_permutation_2p2611n/BRIEF.md"
    let [_, block] := brief.splitOn "### Kernel signatures\n\n```text\n"
      | throwError "Missing signatures"
    let [recorded, _] := block.splitOn "```"
      | throwError "Malformed signatures"
    let pins : Array (Nat × UInt64) := #[
      (170, 15830039500594727016), (250, 3289799606973486642), (394, 3734422464271913987),
      (415, 1360310933707222100), (69, 15527224200785225841), (61, 17013070993970638348),
      (101, 16677932240109341560), (118, 6069257169647277249), (66, 4018362085096701923),
      (73, 17221534600307759587), (292, 12411198129966500351), (88, 4259079445507608742),
      (271, 5915081097644882521), (258, 8323360267815077499), (106, 6172234289636643140),
      (292, 3304877437069723830), (331, 15795839244761812384), (192, 13723923816847526414),
      (218, 7458811682261632799), (783, 51485442490063309), (841, 1931368548727603312),
      (216, 4889415700674888583), (230, 12542574553255305725), (158, 17720918542996890873),
      (330, 8565346048330529679), (279, 13981343811570450748), (153, 14261164587983707271),
      (169, 14711574517246682998), (46, 6888452313017056722), (128, 606133758134221854),
      (101, 6032985088786460719), (107, 17438188158209967495), (78, 634657720800897425),
      (109, 8322863628784184220), (187, 10685126089713849629), (393, 10826817622785410768),
      (369, 12060683819846973383), (98, 4642380159790421146), (41, 12470641126606945620),
      (96, 18074255842833806013), (99, 7295343818079398848), (97, 16097451703970969428),
      (276, 6109660228452539972), (88, 9741744972434379732), (350, 15197988454579861574),
      (256, 10886270805357707521), (143, 815507820031401189), (263, 1411500951530040892),
      (124, 10874457390760035378), (325, 9799415636506427110), (100, 15131997236264457755),
      (100, 6101879384636867476), (98, 17204008657202489754), (110, 2591339277733834880),
      (110, 7610210522510482281), (36, 13897049436562343500), (234, 6716952858057337966),
      (69, 13122295469940808445), (103, 9452694140256269410), (261, 14402215703049758223),
      (121, 6539549715930807506), (128, 8655107747784426902), (97, 4109433996460454531),
      (159, 3959707958479922974), (224, 17498886236931737741), (169, 17149613269831853954),
      (111, 7472684743908111911), (106, 7735402088787289584), (307, 2328979996659122624),
      (337, 4046948494507627855), (357, 3529728494798705856), (110, 12722304730528156856),
      (132, 18358419400369366489), (90, 12176436865967312545), (117, 16592218141206587337),
      (116, 12170175754361003826), (257, 13662558643091580269), (214, 9338793123292710626),
      (303, 14167510393308961652), (120, 3332844458016277562), (129, 17445173062542712788),
      (161, 18225847111020814669), (132, 14314140320200634901), (76, 6063659238482076919),
      (181, 2712016326953565667), (276, 5034441259312314754), (131, 8138286632548836203),
      (259, 5863572017430063916), (145, 7326459680033879574), (457, 2899028309141401795),
      (212, 16320697971541440655), (414, 3286090864315927844), (547, 14805826762800830590),
      (450, 5065485208859411104), (156, 4233490069087946096), (378, 13596432725395541759),
      (201, 10526406571904361080), (393, 10061135326213621484), (312, 14035924146627715385),
      (352, 4943865877565445139), (226, 12237669712331434448), (210, 4844414660111420752),
      (182, 11399317833662083496), (112, 17207010698268318481), (223, 4939863985953662851),
      (130, 262019745379270722), (223, 18008313202693789284), (264, 2321658737459216715),
      (180, 7174843527208136420), (203, 15729940931299811075), (102, 10201434527889515758),
      (108, 4984296592575073716), (162, 4808952860474931), (191, 12549446395347984826),
      (157, 2667069134865335548), (275, 1729673199205535087), (599, 5668951071715167448),
      (231, 5514758485547703753), (315, 7430072788079437236), (265, 1238253843340305288),
      (280, 8690886396371271008), (281, 8162757768348449044), (118, 15489461051747155645),
      (59, 6614729195137373792), (112, 14564974512228930545), (61, 270660721099468307),
      (101, 15441090879109822187), (186, 15950733138728875065), (238, 1922856507691492578),
      (676, 4712713345003091580), (131, 9477319181001467136), (488, 332064598132764209),
      (311, 10313527680747111554), (211, 11351023702782821318), (220, 648469357297009556),
      (273, 17290998781434840463), (259, 5118554514407869965), (157, 12196712683337645848),
      (662, 9216011387255452878), (491, 4446616801962810431), (581, 5691423087379388444),
      (72, 5583742778796343475), (250, 17091846626395473212), (390, 6340612466898381818),
      (117, 5718371543978201038), (557, 12966724464090600408), (99, 7214755395476481561),
      (92, 2388443515455198365), (46, 18278862699885514401), (75, 15426635589593972889),
      (114, 5729064943578677492), (100, 11147698956034594775), (307, 9880332967512746633),
      (272, 9226323589479916531), (105, 5173926509183273086), (115, 14973575682552659713),
      (105, 5292786183728154415), (135, 9548713513150342342), (148, 8827636940784402909),
      (153, 16631182148964960175), (79, 11314521044330884965), (859, 6128225293642287521),
      (144, 2830099118304904275), (711, 4194114569732042285), (88, 6557847372807442723),
      (158, 17034589489796644232), (466, 6517954297583739767), (98, 7587565308089296243),
      (116, 12797671631791733094), (160, 15838435493818106098), (115, 10445875645536348578),
      (172, 6130885389891059103), (135, 9702526271825075515), (202, 9204396972421511540),
      (499, 1401897618803516623), (73, 16636813754270950397), (107, 10610903412847457695),
      (220, 3508051574679365627), (186, 1901472413459756700), (250, 13595431192203785396),
      (140, 14749537317047382257), (230, 14727456721456117689)]
    let mut remaining := recorded
    let mut count := 0
    let info ← getConstInfo cap
    let some body := info.value? true | throwError "Missing proof"
    let mut todo := #[body]
    while !todo.isEmpty do
      let pf := todo.back!
      todo := todo.pop
      if pf.isAppOfArity ``And.intro 4 then
        todo := (todo.push pf.appArg!).push pf.appFn!.appArg!
      else
        let .const n _ := pf | throwError "Expected component"
        let ci ← getConstInfo n
        let some (len, digest) := pins[count]? | throwError "Unexpected component {n}"
        let entry := (remaining.take len).toString
        unless hash (entry, reprStr (n, ci.levelParams, ci.type)) == digest do
          throwError "Explicit kernel type or BRIEF.md mismatch at {n}"
        if render then
          let e := mkConst n (ci.levelParams.map mkLevelParam)
          let fmt := f!"{← ppExpr e} : {← ppExpr ci.type}"
          let signature := fmt.pretty 120 ++ "\n"
          unless signature == entry do throwError "BRIEF.md signature mismatch at {n}"
        remaining := (remaining.drop len).toString
        count := count + 1
    unless count == pins.size && remaining.isEmpty do throwError "Unexpected extra signature"
    if render then IO.println s!"PASS {count} kernel signatures match BRIEF.md"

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
private def usedDefinitions (env : Environment) (pool : Std.HashSet Name) (root : Name) (report := true) :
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
    match consts.find? n with
    | some (.defnInfo _) | some (.opaqueInfo _) => pure ()
    | _ => continue
    if (env.getProjectionFnInfo? n).isSome || (declRangeExt.find? env n).isNone then continue
    unless seen.contains n do throw (IO.userError s!"Unreachable definition {n}")
    count := count + 1
  unless count > 0 do throw (IO.userError s!"No ranged definitions for {root}")
  if report then IO.println s!"PASS {count} ranged definitions reachable from {root}"

private def moduleSizes : Array (Name × Array Nat) := #[
  (`RhoFloor.Frontier.Track93, #[1,0,1,1,0,1,0]),
  (`RhoFloor.Frontier.Track93Assembly, #[11,2,13,4,0,6,2]),
  (`RhoFloor.Frontier.Track93Calibration, #[18,5,23,9,0,14,5]),
  (`RhoFloor.Frontier.Track93Collision, #[3,4,7,3,0,3,4]),
  (`RhoFloor.Frontier.Track93Construction, #[7,1,8,5,0,6,1]),
  (`RhoFloor.Frontier.Track93Cycles, #[6,0,6,5,0,5,0]),
  (`RhoFloor.Frontier.Track93DetectEight, #[4,8,12,3,1,4,8]),
  (`RhoFloor.Frontier.Track93Draws, #[15,2,17,9,0,12,2]),
  (`RhoFloor.Frontier.Track93Eight, #[20,21,41,8,0,14,21]),
  (`RhoFloor.Frontier.Track93Energy, #[15,7,22,4,2,10,7]),
  (`RhoFloor.Frontier.Track93Entropy, #[7,20,27,5,10,6,20]),
  (`RhoFloor.Frontier.Track93Events, #[8,4,12,5,0,6,4]),
  (`RhoFloor.Frontier.Track93Failure, #[15,4,19,8,0,12,4]),
  (`RhoFloor.Frontier.Track93Fixed, #[5,1,6,3,0,4,1]),
  (`RhoFloor.Frontier.Track93Geometry, #[11,5,16,5,1,7,5]),
  (`RhoFloor.Frontier.Track93Greedy, #[5,2,7,3,0,4,2]),
  (`RhoFloor.Frontier.Track93Isolation, #[3,2,5,3,0,3,2]),
  (`RhoFloor.Frontier.Track93Log, #[4,1,5,2,0,2,1]),
  (`RhoFloor.Frontier.Track93Matching, #[3,6,9,2,1,2,6]),
  (`RhoFloor.Frontier.Track93Matrix, #[10,0,10,4,0,8,0]),
  (`RhoFloor.Frontier.Track93Means, #[5,12,17,3,0,4,12]),
  (`RhoFloor.Frontier.Track93Pairs, #[5,5,10,4,0,4,4]),
  (`RhoFloor.Frontier.Track93Projection, #[8,2,10,3,0,5,2]),
  (`RhoFloor.Frontier.Track93Ramsey, #[4,5,9,3,1,3,5]),
  (`RhoFloor.Frontier.Track93Rank, #[10,1,11,5,0,7,1]),
  (`RhoFloor.Frontier.Track93Rates, #[7,2,9,4,0,6,2]),
  (`RhoFloor.Frontier.Track93Readings, #[7,4,11,5,0,5,4]),
  (`RhoFloor.Frontier.Track93Retained, #[4,8,12,3,3,4,8]),
  (`RhoFloor.Frontier.Track93Risk, #[3,4,7,3,0,3,4]),
  (`RhoFloor.Frontier.Track93Rows, #[17,7,24,9,0,13,7]),
  (`RhoFloor.Frontier.Track93Savings, #[6,7,13,5,0,5,7]),
  (`RhoFloor.Frontier.Track93Selection, #[10,8,18,4,0,5,8]),
  (`RhoFloor.Frontier.Track93Simplex, #[6,0,6,5,0,6,0]),
  (`RhoFloor.Frontier.Track93Slope, #[9,0,9,8,0,8,0]),
  (`RhoFloor.Frontier.Track93Syndrome, #[5,2,7,5,0,5,2]),
  (`RhoFloor.Frontier.Track93Table, #[9,1,10,5,0,6,1]),
  (`RhoFloor.Frontier.Track93Tail, #[8,7,15,3,3,5,7]),
  (`RhoFloor.Frontier.Track93Tiles, #[17,0,17,8,0,11,0]),
  (`RhoFloor.Frontier.Track93Uniform, #[12,1,13,7,0,9,1])]

private def audit (mods : Array Name) : MetaM Unit := do
  let env := (← getEnv).setExporting false
  signatures false
  let umbrella := `RhoFloor.Frontier.Track93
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
  unless mods.size == moduleSizes.size do throwError "Unexpected inventory"
  for m in mods, row in moduleSizes do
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
    unless row == (m, #[total-num,num,total,pub,priv,pub+gen,hiddenInfo]) do
      throwError "Module inventory changed at {m}"
    roots := roots ++ data.constNames
    hidden := hidden + num
    hiddenThms := hiddenThms + priv
    helpers := helpers + gen
    IO.println s!"{m} {total-num} {num} {total} {pub} {priv} {pub+gen} {hiddenInfo}"
  unless capSeen do throwError "No umbrella"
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
    if entry.fileName.startsWith "Track93" && entry.fileName.endsWith ".lean" then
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
  let some tail := (← getRef).getTailPos? | throwError "Missing audit tail"
  let source := (← getFileMap).source
  let suffix := (tail.extract source source.rawEndPos)
  let env ← getEnv
  match Parser.runParserCategory env `term suffix with
  | .error msg => throwError "Expected a single final body {msg}"
  | .ok _ => pure ()
  let input := Parser.mkInputContext source (← getFileName)
  let pm := { env := env, options := ← getOptions : Parser.ParserModuleContext }
  let (cmd, state, errors) := Parser.parseCommand input pm { pos } {}
  let some last := cmd.getTailPos? | throwError "No final position"
  let endState := Parser.whitespace.run input pm (Parser.getTokenTable env)
    ((Parser.mkParserState source).setPos last)
  unless !endState.hasError && input.atEnd endState.pos do
    throwError "Unexpected content after audit"
  unless !errors.hasErrors && input.atEnd state.pos do
    throwError "Audit must be the final command"
  liftTermElabM do signatures true
  let mut pool : Std.HashSet Name := {}
  for m in env.header.moduleNames, data in env.header.moduleData do
    if m.toString.startsWith "RhoFloor.Frontier.Track93" then
      for n in data.constNames do pool := pool.insert n
  usedDefinitions env pool cap false
  let locals := env.checked.get.constants.map₂.toList.map Prod.fst
  usedDefinitions env (Std.HashSet.ofList locals) `main
