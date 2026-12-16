import Lean
import RhoFloor.Frontier.Track97

-- Ordered direct components. Pins include the rendered length, ordinary text,
-- fully explicit text and the complete constructor representation of the type.
private def typePins : Array (Lean.Name × Nat × UInt64 × UInt64 × UInt64) := #[
  (`RhoFloor.Track97.batch_range, 158, 1646932668295647849, 11032416918441071075, 362123912342133030),
  (`RhoFloor.Track97.last_group, 443, 15899027741319739158, 9887942108352946950, 15091437034547072822),
  (`RhoFloor.Track97.descend, 248, 4499559647014210261, 12893362873573541023, 5486529527000753538),
  (`RhoFloor.Track97.fixed_rounds, 318, 502937253206966248, 6513427975500543492, 10773255602945261286),
  (`RhoFloor.Track97.descent_window, 171, 9773809177139519369, 4191396085065601354, 2696202631295436835),
  (`RhoFloor.Track97.hostile_ceiling, 378, 2401000665590807005, 3934235935981591413, 16720423253142510113),
  (`RhoFloor.Track97.budget_window, 127, 6895945088623862585, 7057768491721110107, 5730005253693302114),
  (`RhoFloor.Track97.flat_capacity, 106, 11996785889547394339, 10123532273097382506, 15683943072241412248),
  (`RhoFloor.Track97.tensor_power, 391, 9860478255150619254, 2648782040746830353, 2346094731194133312),
  (`RhoFloor.Track97.axis_size, 113, 2317146291752454450, 6150998199370250771, 562392049593884756),
  (`RhoFloor.Track97.xor_rows, 143, 5081744599368718914, 16704461451467082179, 15880261288182860988),
  (`RhoFloor.Track97.tree_account, 94, 4580515988737979804, 2132593077690131357, 6122041274547912291),
  (`RhoFloor.Track97.copy_count, 154, 3204362274989926480, 6448641012133105956, 13048485587962844507),
  (`RhoFloor.Track97.charged, 109, 9764905411592622010, 12293797174922594492, 5250527977221787248),
  (`RhoFloor.Track97.pad_level, 241, 1677447108247126650, 11554336872655463887, 962498672456696977),
  (`RhoFloor.Track97.pay_level, 229, 4456704345465709629, 16865902812002231454, 9552102735441288297),
  (`RhoFloor.Track97.rank_floor, 100, 10754685671103747952, 11254007280177964818, 12831743209880532938),
  (`RhoFloor.Track97.bill_bound, 386, 15448548498996500707, 1701889532774190162, 5673460214742412684),
  (`RhoFloor.Track97.graph_price, 338, 2066625259768489473, 16047016908437414477, 3406100416169374446),
  (`RhoFloor.Track97.unit_price, 405, 8652052722662963093, 6241583058214874809, 5213000359849393700),
  (`RhoFloor.Track97.odd_coeff, 158, 15997128576316411519, 3957719427622815723, 1627113710577161660),
  (`RhoFloor.Track97.derivative_counts, 210, 8065088204804533075, 7807248206893166638, 7774209780112777373),
  (`RhoFloor.Track97.even_power_sums, 153, 18125538739727341647, 4698412757275841270, 6004865393911117860),
  (`RhoFloor.Track97.fill_moments, 175, 17861546710856694625, 7487430644561218669, 14852048496869996572),
  (`RhoFloor.Track97.vandermonde_moments, 236, 13618930445616881164, 1397764831257022141, 1033482478830694745),
  (`RhoFloor.Track97.schedule_exists, 201, 6829369110551183913, 10571715044375824764, 13387575987809382253),
  (`RhoFloor.Track97.mode_overhead, 319, 3215545224166388468, 4123301285486981143, 13187339483731477429),
  (`RhoFloor.Track97.pad_fourier, 120, 16770358739046543790, 711510826274005631, 8885210930093679026),
  (`RhoFloor.Track97.phase_shift, 344, 15403670064533234090, 6060351061512187018, 13076603612272130567),
  (`RhoFloor.Track97.charged_split, 589, 8140654824722382614, 11816305646169626524, 10818775324013217910),
  (`RhoFloor.Track97.qp_dichotomy, 1161, 13364754747102336326, 4794923344742770574, 14236463941419221210),
  (`RhoFloor.Track97.triangular, 117, 13933954418475692175, 15708210679409154532, 13673700060285242136),
  (`RhoFloor.Track97.close_history, 302, 18408725666355989142, 2238155244793898189, 102704217278195986),
  (`RhoFloor.Track97.substitution, 252, 1986602330900075148, 17749329629411157453, 6189954406643768107),
  (`RhoFloor.Track97.self_loop, 67, 14104711280560157298, 17610438568232710019, 10129212783444114780),
  (`RhoFloor.Track97.mc_power, 656, 4735183417174357600, 12033455332599772941, 4305063040079811069),
  (`RhoFloor.Track97.single_mc, 218, 3939463642893647158, 13871626158421775084, 16586991980431738667),
  (`RhoFloor.Track97.power_ratio, 115, 18357773053003907151, 16091467192839111816, 6684439387467180962),
  (`RhoFloor.Track97.absorb, 102, 15724626014250205529, 6950981552939727252, 14647355843218073155),
  (`RhoFloor.Track97.absorb_log, 109, 12564784137004712395, 18370361207064301207, 14988055779183662214),
  (`RhoFloor.Track97.poly_batch, 118, 9932544732151357255, 3718300640159814463, 2566515935655350701),
  (`RhoFloor.Track97.exponent, 117, 11183739358232559955, 8342000506886927963, 15549968964139316240),
  (`RhoFloor.Track97.choose_block, 99, 10972089328003220535, 8821053360791113116, 2270109908007344400),
  (`RhoFloor.Track97.loss_inf, 56, 14282346110993623616, 10880847214032888242, 15919645168194523645),
  (`RhoFloor.Track97.blocking, 168, 1851689487371059239, 11452410151704579300, 14347609806401134670),
  (`RhoFloor.Track97.retention_factor, 128, 5256200594083751269, 203234537737514982, 15827575308458434375),
  (`RhoFloor.Track97.beta_factor, 81, 14769747752947906372, 18435280100574048172, 12754677103335855957),
  (`RhoFloor.Track97.certified_beta, 106, 12380232099588206431, 4191999244079078685, 17197262333704559195),
  (`RhoFloor.Track97.certified_ceiling, 222, 10743071421485304284, 12861897305973085943, 6136951806237386375),
  (`RhoFloor.Track97.demand_cs, 84, 9423873999622404646, 11349996760059861087, 16448733755594673774),
  (`RhoFloor.Track97.balanced, 339, 5218884661100817755, 17932589309441250509, 3060285046575248332),
  (`RhoFloor.Track97.both_layouts, 587, 7444067504677393125, 14246287555870351367, 17401639663124853616),
  (`RhoFloor.Track97.packing_factor, 83, 13412648838457179643, 12123683354072726261, 6057893260056778290),
  (`RhoFloor.Track97.geometric_loss, 321, 3754941956681539634, 17843654374025922241, 325744089005196705),
  (`RhoFloor.Track97.minimax, 144, 4020922212910151731, 10742932357599715543, 13848824347543173221),
  (`RhoFloor.Track97.sqrt_ceiling, 131, 6333822185927288216, 8255603345530453155, 10778686594029040749),
  (`RhoFloor.Track97.direct_bit, 112, 512050234120655010, 4936486164018876713, 13886564383622911344),
  (`RhoFloor.Track97.stable_step, 321, 14145469390997643658, 9535813862111419406, 14649987137139364051),
  (`RhoFloor.Track97.stable_transcript, 372, 16315867187224834856, 16443144020960036855, 13421562201894066701),
  (`RhoFloor.Track97.oracle_obstruction, 334, 10331660011627337078, 130372355824617769, 10863889437964817631),
  (`RhoFloor.Track97.processor_member, 550, 1842576505362814943, 14926479554531223656, 10658960225271778418),
  (`RhoFloor.Track97.power_padding, 217, 6220255429314012027, 567138229802501682, 15535577119957768453),
  (`RhoFloor.Track97.parity_complete, 839, 796007132064432525, 3673985180599832415, 14250374132796692934),
  (`RhoFloor.Track97.volume_upper, 269, 13219511056284241101, 7905550973097367174, 11195387156907392791),
  (`RhoFloor.Track97.forced_suffix, 162, 14666609412261969394, 11623130797314430511, 14853527262151006995),
  (`RhoFloor.Track97.chunk_fill, 229, 16773293697597229876, 11398151907778535652, 17064316269113163686),
  (`RhoFloor.Track97.pin_filler, 115, 8170951668135997664, 14195977065548552014, 4045604924367772618),
  (`RhoFloor.Track97.contraction, 224, 5939506836422289621, 11008052862378290799, 9482868036385526731),
  (`RhoFloor.Track97.weight_claims, 227, 15941317559462479142, 5609270712228261861, 13550962777913347879),
  (`RhoFloor.Track97.diagonal, 84, 8861313050572789625, 12461758641986169967, 9738792668448047363),
  (`RhoFloor.Track97.private_growth, 438, 17954777791639988963, 8887445411373290009, 16437448632227499540),
  (`RhoFloor.Track97.public_saving, 241, 79076656126627013, 8684973684044279936, 16001687764662508523),
  (`RhoFloor.Track97.enumeration_time, 105, 15687586048814423050, 15429866698824317966, 4322689347860401024),
  (`RhoFloor.Track97.joint_verifier, 171, 8211763074154974452, 14039115679002432741, 16306286207760648710),
  (`RhoFloor.Track97.parity_paths, 202, 10548872112525516988, 14432105457872557857, 3968868597804716232),
  (`RhoFloor.Track97.bits_top, 91, 17847151626876370909, 15900757940370089664, 2143583545134555578),
  (`RhoFloor.Track97.scale_top, 117, 15767403772534918457, 15737064551544113043, 7270668780111081201),
  (`RhoFloor.Track97.choose_scale, 128, 18063444946188295357, 17005993429698631056, 5581969174969229180),
  (`RhoFloor.Track97.both_caps, 248, 8759509158745702843, 6741420185841944524, 12217965851583178964),
  (`RhoFloor.Track97.record_slack, 278, 18245769682523898237, 13619344265320350554, 10868780423670016323),
  (`RhoFloor.Track97.eval_ratio, 267, 13302734003765711636, 7784860870240873427, 10060275768230762693),
  (`RhoFloor.Track97.absorb_batches, 160, 5964462581385487317, 2201253087762578576, 17171772086828229825),
  (`RhoFloor.Track97.qp_clock, 198, 8980613560493723895, 7043535439513572655, 2909457055918327397),
  (`RhoFloor.Track97.storage, 280, 16769556996583189322, 10590577891030084128, 11496482570786056575),
  (`RhoFloor.Track97.word_budget, 557, 9029334662908782838, 13310560738642105444, 14324814787589565890),
  (`RhoFloor.Track97.bucket_onto, 146, 204778956045961547, 6318087505347758396, 16049784653946375458),
  (`RhoFloor.Track97.kernel_size, 238, 7055199980422643250, 12283661580348749705, 7295861033500250482),
  (`RhoFloor.Track97.selector_size, 324, 2547765523680728631, 14966312174385780018, 16486740638574051860),
  (`RhoFloor.Track97.parity_pin, 296, 10424081463704558661, 6336966561911121952, 9955825217678006598),
  (`RhoFloor.Track97.zero_repair, 233, 10794685940705184135, 15084146983469361024, 11605139019627255606),
  (`RhoFloor.Track97.masked_row, 230, 12691041886920648520, 1513538795721894106, 17965514791496756355),
  (`RhoFloor.Track97.fourier_invert, 260, 7534633238089743962, 17543970644856370051, 10966842241447934),
  (`RhoFloor.Track97.profile, 386, 7692610117235137604, 4028729507398741438, 9794663980459202336),
  (`RhoFloor.Track97.selector_sum, 345, 14878509396549107968, 18323959388369226382, 16395981258057884404),
  (`RhoFloor.Track97.eval_onto, 188, 5159665578177103518, 14760948801957135389, 15556809309857928239),
  (`RhoFloor.Track97.eval_parity, 343, 8212490095985032369, 4155721809244742736, 8520284278880793596)]

-- The fresh runtime environment lacks printer extensions. Both passes check the
-- pairing above. During elaboration also reproduce the exact text with notation.
private def signatures (render : Bool) : Lean.MetaM Unit := Lean.withOptions
    (fun opts => ((opts.set `pp.maxSteps 500000).set `pp.deepTerms true).set `pp.explicit false) do
  let brief ← IO.FS.readFile "sketches/frontier_tracks/track97_seam18a_rect_mm_ports_and_qp_lower_bound/BRIEF.md"
  let [_, stdout] := brief.splitOn "### Verbatim stdout\n\n```text\n"
    | throwError "Missing signature block"
  let [recorded, _] := stdout.splitOn "\n```"
    | throwError "Missing end of signature record"
  let info ← Lean.getConstInfo `RhoFloor.Track97.track97_master_capstone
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
      let some (name, len, textHash, explicitHash, typeHash) := typePins[count]?
        | throwError "Unrecorded component {n}"
      unless n == name && hash (reprStr ci.type) == typeHash do
        throwError "Explicit kernel type mismatch at {n}"
      let text := (remaining.take len).toString
      unless text.length == len && hash text == textHash do
        throwError "BRIEF.md signature mismatch at {n}"
      if render then
        let raw ← Lean.withOptions (fun o => o.set `pp.explicit true) do
          return (← Lean.Meta.ppExpr ci.type).pretty 120
        unless hash raw == explicitHash do throwError "Explicit printer mismatch at {n}"
        let e := Lean.mkConst n (ci.levelParams.map Lean.mkLevelParam)
        let fmt := f!"{← Lean.Meta.ppExpr e} : {← Lean.Meta.ppExpr ci.type}"
        let signature := fmt.pretty 120 ++ "\n"
        unless remaining.startsWith signature && text == signature do
          throwError "Printed signature mismatch at {n}"
      remaining := (remaining.drop len).toString
      count := count + 1
  unless count == 96 && count == typePins.size && remaining.isEmpty do throwError "Incomplete signature comparison"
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

private def cap := `RhoFloor.Track97.track97_master_capstone
private def umbrella := `RhoFloor.Frontier.Track97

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
      unless ty == (← getConstInfo n).type && (← Meta.isDefEq ty wanted) do throwError "Type mismatch {n}"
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
  (`RhoFloor.Frontier.Track97, #[1,0,1,1,0,1,0]),
  (`RhoFloor.Frontier.Track97Batch, #[7,0,7,5,0,6,0]),
  (`RhoFloor.Frontier.Track97Ceiling, #[3,0,3,3,0,3,0]),
  (`RhoFloor.Frontier.Track97Charge, #[23,9,32,12,0,15,9]),
  (`RhoFloor.Frontier.Track97Derivative, #[7,5,12,5,2,6,5]),
  (`RhoFloor.Frontier.Track97Dichotomy, #[14,2,16,6,0,9,2]),
  (`RhoFloor.Frontier.Track97Feedback, #[13,1,14,6,0,8,1]),
  (`RhoFloor.Frontier.Track97Growth, #[8,7,15,8,0,8,7]),
  (`RhoFloor.Frontier.Track97Motif, #[21,0,21,11,0,17,0]),
  (`RhoFloor.Frontier.Track97Oracle, #[8,5,13,4,1,5,5]),
  (`RhoFloor.Frontier.Track97Padding, #[9,3,12,4,0,4,3]),
  (`RhoFloor.Frontier.Track97Processor, #[11,5,16,11,0,11,5]),
  (`RhoFloor.Frontier.Track97Scale, #[17,0,17,10,0,13,0]),
  (`RhoFloor.Frontier.Track97Selector, #[17,5,22,11,0,15,5])]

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
  unless roots.size == 201 && distinctNames.size == 201 do throwError "Kernel inventory changed"
  unless capSeen && expected.size == 96 do throwError "Unexpected component count"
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
    if entry.fileName.startsWith "Track97" && entry.fileName.endsWith ".lean" then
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
  liftTermElabM do
    signatures true
    leaves (Std.HashSet.ofArray (typePins.map Prod.fst))
  let locals := env.checked.get.constants.map₂.toList.map Prod.fst
  usedDefinitions env (Std.HashSet.ofList locals) `main
  main
