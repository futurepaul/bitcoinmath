-- Kernel inventory and source signature checks adapted from Tracks 91 and 96.
import Lean
import RhoFloor.Frontier.Track98

-- Proof order, rendered length, BRIEF signature hash and explicit kernel type hash.
-- Hash the derived Expr constructor representation (including universes, implicit
-- arguments and instances) because the cached Expr hash has only 32 bits.
private def typePins : Array (Lean.Name × Nat × UInt64 × UInt64) := #[
  (`RhoFloor.Track98.projected_interpolation, 288, 15341478186605054612, 16922378429574596296),
  (`RhoFloor.Track98.local_inputs, 782, 9711037872838427493, 4630342935268924984),
  (`RhoFloor.Track98.from_doubling, 1904, 17861529388526627793, 5094098238193826205),
  (`RhoFloor.Track98.conversion_model, 224, 11955687614080171555, 13085798627943272171),
  (`RhoFloor.Track98.description_exact, 139, 13954886598473938169, 15681510741784405337),
  (`RhoFloor.Track98.enumeration, 394, 20018705363704489, 2012662402194667862),
  (`RhoFloor.Track98.triple_capacity, 117, 14550298543890106737, 8658468369968088679),
  (`RhoFloor.Track98.key_growth, 291, 8415564286613638013, 17292843336693572932),
  (`RhoFloor.Track98.rejection_factor, 102, 8591817157930516470, 12939894571478327573),
  (`RhoFloor.Track98.rejection_recurrence, 171, 18152058168457958743, 13292852368859443236),
  (`RhoFloor.Track98.error_lists, 115, 6729379434929775496, 12750620315630498797),
  (`RhoFloor.Track98.pair_interval, 108, 9333384793517393261, 1388063162298386520),
  (`RhoFloor.Track98.pair_bijection, 132, 427743555275295990, 14499466456594611999),
  (`RhoFloor.Track98.pair_width, 114, 6619367887454571388, 4380713525146260380),
  (`RhoFloor.Track98.heavy_saving, 199, 11384347062181309977, 14648822381652340857),
  (`RhoFloor.Track98.few_saving, 315, 7322077993960996485, 15057824159897883296),
  (`RhoFloor.Track98.budget_witness, 365, 236652140851249310, 1471262469313934919),
  (`RhoFloor.Track98.chart_det, 171, 16380663590825050968, 13119194350459125060),
  (`RhoFloor.Track98.chart_pair, 237, 12282280422992302253, 8111218085159417648),
  (`RhoFloor.Track98.kernel_rank, 208, 8567056513019999307, 12750248350620239461),
  (`RhoFloor.Track98.repair_bijective, 288, 2652914255452216939, 8061394456446670719),
  (`RhoFloor.Track98.repair_radius, 282, 3935831258140076356, 13867089952562675049),
  (`RhoFloor.Track98.joint_syndrome, 630, 4925217773470776472, 17835415356303750803),
  (`RhoFloor.Track98.chart_grade, 216, 8532808271541949007, 5009918745747902636),
  (`RhoFloor.Track98.chart_rate, 338, 7434896948606927928, 3294725700876146259),
  (`RhoFloor.Track98.chart_miss, 379, 1450608266658071865, 12948989554444435325),
  (`RhoFloor.Track98.independent_charts, 204, 9677065535762499006, 10492580242928624639),
  (`RhoFloor.Track98.completion, 344, 9812723683564144458, 11664610021965251169),
  (`RhoFloor.Track98.distinct_pivots, 243, 13021175261637907423, 8052770533343479019),
  (`RhoFloor.Track98.gf_recovery, 323, 6822313249343962272, 11049591710396337806),
  (`RhoFloor.Track98.pivot_restore, 203, 1538491474169832630, 11654784369881674062),
  (`RhoFloor.Track98.orient, 204, 1988899219701428599, 18130098506334916138),
  (`RhoFloor.Track98.extend_program, 534, 12990100783210920011, 13445283082222625849),
  (`RhoFloor.Track98.all_swap, 231, 15957922887037847509, 2700861601014780809),
  (`RhoFloor.Track98.history, 300, 7441087052471135361, 10661019012376868931),
  (`RhoFloor.Track98.vector_cost, 166, 2141633757223065018, 17691408918022002080),
  (`RhoFloor.Track98.opposite_flats, 381, 6089445554029498323, 5204377728561008850),
  (`RhoFloor.Track98.local_mask, 519, 17458689824423337271, 3382003707743671621),
  (`RhoFloor.Track98.price_bound, 101, 12453706228078762607, 3960321309863221806),
  (`RhoFloor.Track98.compression, 378, 3919456054224506087, 11908632012920781780),
  (`RhoFloor.Track98.stretch_hole, 140, 10944892070263371567, 9906774950967051801),
  (`RhoFloor.Track98.exact_coverage, 474, 4672759012392469490, 2980012348770467024),
  (`RhoFloor.Track98.checked_log, 180, 7353418570366003519, 9131841107996403000),
  (`RhoFloor.Track98.log_two_bounds, 90, 10474361710284636028, 3366099106658861664),
  (`RhoFloor.Track98.entropy_crossing, 166, 6595752082608346603, 8622559997752496563),
  (`RhoFloor.Track98.crossing_exists, 117, 3883971986385548444, 6097024124177888215),
  (`RhoFloor.Track98.toy_free, 134, 431061781412786460, 1644174191852825501),
  (`RhoFloor.Track98.toy_polar, 183, 11900116083414677412, 16272943730475177799),
  (`RhoFloor.Track98.toy_sep, 79, 6724215059673756615, 4746402094947444727),
  (`RhoFloor.Track98.toy_local, 81, 388333964163509968, 8557897988762937938),
  (`RhoFloor.Track98.toy_replay, 323, 9102913060433053065, 2095290630689211508),
  (`RhoFloor.Track98.grouped_count, 214, 8632046183641763386, 16249449809731657982),
  (`RhoFloor.Track98.grouped_mean, 253, 9567367575204046108, 886199076091692562),
  (`RhoFloor.Track98.grouped_independence, 341, 3024346636792365894, 13557904830256896320),
  (`RhoFloor.Track98.conditioned_loss, 186, 1886924427803768529, 12143953461583201324),
  (`RhoFloor.Track98.conditioned_miss, 387, 16731201760725695448, 13097999380773568222),
  (`RhoFloor.Track98.wrong_plane, 494, 16752745991926450083, 4046083165797917579),
  (`RhoFloor.Track98.edge_test, 514, 18174279650634722978, 14109563184850853979),
  (`RhoFloor.Track98.global_chart, 763, 2645452968503627928, 5243643665043469458),
  (`RhoFloor.Track98.log_grade, 115, 9692424026764284348, 10440712079848356793),
  (`RhoFloor.Track98.label_slack, 160, 6961945483382277146, 2529897879991010710),
  (`RhoFloor.Track98.block_count, 169, 5409475900836459712, 8043589820039767282),
  (`RhoFloor.Track98.slot_mass, 124, 545064538116384679, 6194945705650008792),
  (`RhoFloor.Track98.isolation, 339, 15340404415847805426, 9952437499392775633),
  (`RhoFloor.Track98.moore_test, 220, 9740097389099797764, 17862929122313835436),
  (`RhoFloor.Track98.moore_kernel, 306, 4298659309938590033, 12894776999111910022),
  (`RhoFloor.Track98.balanced, 158, 13804774416418121179, 4789993267439617696),
  (`RhoFloor.Track98.affine_parity, 200, 12677835998911188156, 5057389358765142058),
  (`RhoFloor.Track98.cheap_flat, 322, 7957103679563985166, 390491450491678863),
  (`RhoFloor.Track98.longest_hole, 417, 8853901384710189334, 5578601216953224636),
  (`RhoFloor.Track98.order_wf, 172, 8335374590589811328, 17212331535383241700),
  (`RhoFloor.Track98.primary_minimum, 658, 12811308452617655323, 2780406916993020586),
  (`RhoFloor.Track98.shared_minimum, 253, 11620684248004311996, 13309300609554095640),
  (`RhoFloor.Track98.placement, 730, 2084342951758442520, 17677755556873599214),
  (`RhoFloor.Track98.constant_generator, 217, 15073290677728007617, 5767980760614108449),
  (`RhoFloor.Track98.canonical, 1277, 6874132869772725604, 1920769263669754763),
  (`RhoFloor.Track98.toy_canonical, 421, 12877745262513569815, 5114781927850598449),
  (`RhoFloor.Track98.toy_zero_local, 95, 10653703836537277327, 10990277349860819376),
  (`RhoFloor.Track98.reduction_model, 923, 6568833583500287808, 17531259376134321669),
  (`RhoFloor.Track98.conjunction, 222, 354692284713783124, 15224531098714096806),
  (`RhoFloor.Track98.transported, 605, 4261854801135332454, 2211793470181220287),
  (`RhoFloor.Track98.scaling, 384, 2416926684978595020, 4877310647170958564),
  (`RhoFloor.Track98.power_line, 148, 4901726666873149345, 1041646295006031485),
  (`RhoFloor.Track98.guarded, 285, 10654729601474346206, 4531920539922462187),
  (`RhoFloor.Track98.compose_invariant, 180, 7779332403137038962, 1875086078238331213),
  (`RhoFloor.Track98.triple_guard, 105, 15370090642743767110, 14138744006917620532),
  (`RhoFloor.Track98.gold_apn, 158, 7923004363310610763, 17117577003102118807),
  (`RhoFloor.Track98.inversion_odd, 201, 8119493637529364754, 2689489517729860428),
  (`RhoFloor.Track98.ascend_correct, 401, 9914519828125206614, 5717468861175842965),
  (`RhoFloor.Track98.tree_contradiction, 396, 15181583743548414859, 12768336746844441727),
  (`RhoFloor.Track98.fourth_power, 160, 12188085422188659657, 6200045277486469495),
  (`RhoFloor.Track98.padding_rate, 239, 17392287536757104663, 4937141787099725488),
  (`RhoFloor.Track98.selector_E, 373, 9717679573082123161, 6383464795524528460),
  (`RhoFloor.Track98.selector_E_witness, 244, 6243493311059314532, 11146100223941725996),
  (`RhoFloor.Track98.selector_equivalence, 1667, 9942505264290756679, 8208361420000231189),
  (`RhoFloor.Track98.rr_window, 112, 17800618474821126374, 17794160297614735399),
  (`RhoFloor.Track98.support_density, 232, 9516866586588682385, 13315759667417763674)]

-- The fresh runtime environment lacks printer extensions. Both passes check the
-- pairing above. During elaboration also reproduce the exact text with notation.
private def signatures (render : Bool) : Lean.MetaM Unit := Lean.withOptions
    (fun opts => (opts.set `pp.maxSteps 500000).set `pp.deepTerms true) do
  let brief ← IO.FS.readFile "sketches/frontier_tracks/track98_seam18d_polykey_avoid_omin_and_global_charts/BRIEF.md"
  let [_, stdout] := brief.splitOn "### Verbatim stdout\n\n```text\n"
    | throwError "Missing signature block"
  let [recorded, _] := stdout.splitOn "\n```"
    | throwError "Missing end of signature record"
  let info ← Lean.getConstInfo `RhoFloor.Track98.track98_master_capstone
  let some body := info.value? true | throwError "Missing proof"
  let mut todo := #[body]
  let mut remaining := recorded ++ "\n"
  let mut count := 0
  while !todo.isEmpty do
    let pf := todo.back!
    todo := todo.pop
    if pf.isAppOfArity ``And.intro 4 then
      todo := (todo.push pf.appArg!).push pf.appFn!.appArg!
    else
      let .const n _ := pf | throwError "Expected component"
      let ci ← Lean.getConstInfo n
      let some (name, len, textHash, typeHash) := typePins[count]?
        | throwError "Unrecorded component {n}"
      unless n == name && hash (reprStr ci.type) == typeHash do
        throwError "Explicit kernel type mismatch at {n}"
      let text := (remaining.take len).toString
      unless text.length == len && hash text == textHash do
        throwError "BRIEF.md signature mismatch at {n}"
      if render then
        let e := Lean.mkConst n (ci.levelParams.map Lean.mkLevelParam)
        let fmt := f!"{← Lean.Meta.ppExpr e} : {← Lean.Meta.ppExpr ci.type}"
        let signature := fmt.pretty 120 ++ "\n"
        unless remaining.startsWith signature && text == signature do
          throwError "Printed signature mismatch at {n}"
      remaining := (remaining.drop len).toString
      count := count + 1
  unless count == 97 && count == typePins.size && remaining.isEmpty do throwError "Incomplete signature comparison"
  IO.println s!"PASS {count} kernel signatures match BRIEF.md and explicit type hashes"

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

private def cap := `RhoFloor.Track98.track98_master_capstone
private def umbrella := `RhoFloor.Frontier.Track98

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
      let wanted ← inferType pf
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
    match ci with
    | .defnInfo v => todo := todo ++ v.value.getUsedConstants
    | .opaqueInfo v => todo := todo ++ v.value.getUsedConstants
    | .thmInfo v => todo := todo ++ v.value.getUsedConstants
    | .recInfo v =>
      for r in v.rules do todo := todo ++ r.rhs.getUsedConstants
    | _ => pure ()
  let mut count := 0
  for n in pool do
    match consts.find? n with | some (.defnInfo _) | some (.opaqueInfo _) => pure () | _ => continue
    unless seen.contains n do throw (IO.userError s!"Unreachable definition {n}")
    count := count + 1
  unless count > 0 do throw (IO.userError s!"No kernel definitions for {root}")
  IO.println s!"PASS {count} kernel definitions reachable from {root}"

private def moduleSizes : Array (Name × Array Nat) := #[
  (`RhoFloor.Frontier.Track98, #[1,0,1,1,0,1,0]),
  (`RhoFloor.Frontier.Track98Bridge, #[4,1,5,4,0,4,1]),
  (`RhoFloor.Frontier.Track98Budget, #[20,23,43,13,0,15,23]),
  (`RhoFloor.Frontier.Track98Charts, #[18,3,21,10,0,14,3]),
  (`RhoFloor.Frontier.Track98Codec, #[6,2,8,6,0,6,2]),
  (`RhoFloor.Frontier.Track98Coverage, #[16,12,28,9,0,10,12]),
  (`RhoFloor.Frontier.Track98Entropy, #[7,13,20,4,1,5,13]),
  (`RhoFloor.Frontier.Track98Example, #[14,7,21,5,1,11,7]),
  (`RhoFloor.Frontier.Track98Fibers, #[11,3,14,6,0,7,3]),
  (`RhoFloor.Frontier.Track98Global, #[5,5,10,3,0,4,5]),
  (`RhoFloor.Frontier.Track98Labels, #[12,2,14,7,0,9,2]),
  (`RhoFloor.Frontier.Track98Leaves, #[2,6,8,2,2,2,6]),
  (`RhoFloor.Frontier.Track98Minimum, #[14,4,18,6,0,9,4]),
  (`RhoFloor.Frontier.Track98Selection, #[4,2,6,4,0,4,2]),
  (`RhoFloor.Frontier.Track98Transport, #[9,7,16,9,0,9,7]),
  (`RhoFloor.Frontier.Track98Tree, #[18,13,31,9,0,13,13])]

private def audit (mods : Array Name) : MetaM Unit := do
  signatures false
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
  unless mods.size == moduleSizes.size do throwError "Wrong module count"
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
  unless roots.size == 264 && distinctNames.size == 264 do throwError "Kernel inventory changed"
  unless capSeen && expected.size == 97 do throwError "Unexpected component count"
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
    if entry.fileName.startsWith "Track98" && entry.fileName.endsWith ".lean" then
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
  let (_, state, errors) := Parser.parseCommand input { env := ← getEnv, options := ← getOptions } { pos } {}
  unless !errors.hasErrors && input.atEnd state.pos do
    throwError "Audit must be the final command"
  liftTermElabM do signatures true
  main
  let locals := env.checked.get.constants.map₂.toList.map Prod.fst
  usedDefinitions env (Std.HashSet.ofList locals) `main
