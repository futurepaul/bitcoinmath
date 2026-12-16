import Lean
import RhoFloor.Frontier.Track101

-- Audit traversal and dual signature checks adapted from Track 97.
-- Ordered direct components. Pins include the rendered length, ordinary text,
-- fully explicit text and the complete constructor representation of the type.
private def typePins : Array (Lean.Name × Nat × UInt64 × UInt64 × UInt64) := #[
  (`RhoFloor.Track101.unique_certificate, 173, 10813483394891482406, 10479289092751117245, 5877422864946782105),
  (`RhoFloor.Track101.checked_contraction, 1021, 7173694882170920336, 9173091573734643686, 5875650566738853079),
  (`RhoFloor.Track101.certificate_model, 218, 7536036240504215492, 12429618127016150360, 17707855761816671490),
  (`RhoFloor.Track101.exponent, 286, 12716416649795566687, 12219988051878146235, 11265535437730839639),
  (`RhoFloor.Track101.rank_model, 93, 8494546848272639180, 14715798226042784306, 14907872871209375273),
  (`RhoFloor.Track101.decay_model, 150, 5847685270507331569, 4873475847862442222, 5726338460059245409),
  (`RhoFloor.Track101.price_model, 184, 17981503361477961360, 15819654041420462504, 12721692911720072762),
  (`RhoFloor.Track101.metric_model, 278, 16544276253419237995, 8409249123219750592, 11620599305488158404),
  (`RhoFloor.Track101.single_choice_model, 139, 14167129654427934711, 12537907882666687201, 5926655572322976258),
  (`RhoFloor.Track101.batch_substitution, 281, 5693804208487059506, 17638056111097416509, 8491145320524361735),
  (`RhoFloor.Track101.half_step, 208, 2435156184930104961, 2519201779628168511, 15383232222817490882),
  (`RhoFloor.Track101.exact_descent, 162, 4693434977837866141, 3225767642067163714, 9207480114044044611),
  (`RhoFloor.Track101.descent_instance, 147, 13714912641424552283, 5184454927537602950, 8722952616160224667),
  (`RhoFloor.Track101.polynomial_padding, 98, 10889005524510638275, 8889587677376545541, 11428205249241437207),
  (`RhoFloor.Track101.gain_top, 117, 6684456920006760893, 3916452969862354287, 17910188051221903188),
  (`RhoFloor.Track101.gain_ceiling, 142, 681312812075286480, 9774105343104806307, 10968376534973555127),
  (`RhoFloor.Track101.descent_batches, 341, 2475859337027021481, 12300541480716875561, 8950689670870801504),
  (`RhoFloor.Track101.pad_fourier, 121, 5992774604767326121, 1489442742113063331, 17143355919865692273),
  (`RhoFloor.Track101.charged_dichotomy, 290, 14748027777314219848, 16531635574003535201, 13522970118341259644),
  (`RhoFloor.Track101.entropy_ceiling, 230, 5184740753201187594, 11460798745106441164, 1279127159057218821),
  (`RhoFloor.Track101.fourier_upper, 284, 13818601329353292901, 12377263453475965289, 10996257553864976605),
  (`RhoFloor.Track101.batch_model, 241, 13243545363847467993, 4425153038815321311, 480861383347605511),
  (`RhoFloor.Track101.maximal_board, 120, 2785322262333357752, 12043948907701620800, 4746890918139763762),
  (`RhoFloor.Track101.uniform_model, 105, 3489910834535638868, 18286195488970876082, 6631159926908129237),
  (`RhoFloor.Track101.tape_bound, 204, 6404286583307601395, 16966680565996613301, 7374137824754013587),
  (`RhoFloor.Track101.checker_bound, 158, 9590457928011004873, 10611402500373723545, 8401425107699001998),
  (`RhoFloor.Track101.interpreter_example, 217, 6076170320498203266, 14436689485979570375, 11121421497864499677),
  (`RhoFloor.Track101.address, 154, 16014362032020819576, 4024578751237476915, 10973766794543429586),
  (`RhoFloor.Track101.joined_budget, 315, 15076862684569964314, 3065403584760189280, 10326387788841481674),
  (`RhoFloor.Track101.joined_modes, 697, 13666814302058148912, 14951435850661194810, 10246658399762253613),
  (`RhoFloor.Track101.polynomial_endpoint, 795, 15262427196340483404, 2300803195857081994, 948206403460866448),
  (`RhoFloor.Track101.decay, 331, 7757099484663348280, 5981393088137303460, 7342667434027583561),
  (`RhoFloor.Track101.node_load, 398, 6352966362049833846, 13852785978541771154, 10077121537859505793),
  (`RhoFloor.Track101.heavy_tail, 138, 17688751010008851629, 12854300636962777775, 13313248303747228929),
  (`RhoFloor.Track101.layers, 181, 13267249493837023447, 16845927354502808090, 18216450466120615285),
  (`RhoFloor.Track101.exposure_cost, 170, 13641314661031821605, 17076639052872014903, 13974738177853344039),
  (`RhoFloor.Track101.root_cauchy, 145, 9459302879703213736, 10024664297717585462, 16882711542054792664),
  (`RhoFloor.Track101.root_triangle, 178, 2321214937254055976, 14755486674995843117, 11818113706194821406),
  (`RhoFloor.Track101.ordinary_root, 262, 10455995866695724750, 2355394964625805572, 15051250307777039503),
  (`RhoFloor.Track101.clock_powers, 192, 14925059339874018050, 8747348114060143988, 9522578595406369359),
  (`RhoFloor.Track101.tree_exposure, 606, 5610878668522375967, 2066367638001165435, 13689387257563588615),
  (`RhoFloor.Track101.ordinary_exposure, 243, 5718625215552311788, 5705992313242856576, 13961575240940000905),
  (`RhoFloor.Track101.boundary_budget, 138, 14280905843022804626, 5262305956902592239, 11457355530798532455),
  (`RhoFloor.Track101.load_model, 159, 5690953168927903892, 15680728929855304970, 16623370794454311634),
  (`RhoFloor.Track101.irregular_tail, 256, 8102953525348275718, 18128637175815072418, 15061727869034261217),
  (`RhoFloor.Track101.root_example, 165, 7197404516972364887, 6555522762829294545, 963116323802679185),
  (`RhoFloor.Track101.endpoint_budget_example, 173, 18081591038652986099, 2142201684804614506, 646859640308752551),
  (`RhoFloor.Track101.protected_example, 78, 11514828923088751364, 10354649164543329871, 5928528927868452689),
  (`RhoFloor.Track101.actual_geometry, 423, 10240563962226171961, 338792258039021833, 18067181276808579858),
  (`RhoFloor.Track101.layer_example, 158, 13898269000398862375, 15901303279496494189, 16032107476470936764),
  (`RhoFloor.Track101.ceiling_example, 184, 17766683680938021972, 5455159652731980167, 6831451392377836797),
  (`RhoFloor.Track101.checked_example, 305, 2969728594686826629, 2820987396858872192, 14546278692645374188),
  (`RhoFloor.Track101.job_clock, 248, 4036923622020575769, 14893761759943157204, 246374266925707888),
  (`RhoFloor.Track101.sequential, 325, 7194823469265220963, 13013206569146494901, 7260789597266394655),
  (`RhoFloor.Track101.modes, 449, 4091181665300117899, 16289847126809342465, 9849895266261661314),
  (`RhoFloor.Track101.postorder, 319, 9443022222108392830, 5155694423403176920, 14715846091119190461),
  (`RhoFloor.Track101.heavy_exposure, 384, 14755607634245207219, 9679975184743595791, 3023207971368402362),
  (`RhoFloor.Track101.matched_copy, 157, 10623132297708948064, 16947427602041306064, 1281567035873254691),
  (`RhoFloor.Track101.endpoint_pins, 338, 15253053296229736399, 15555210159855451227, 591065941565067487),
  (`RhoFloor.Track101.word_cap, 74, 17547884557280746265, 11654166968368044426, 8777570209186235939),
  (`RhoFloor.Track101.table_budget, 448, 6795250579455269764, 18316234569098720429, 16123125812203271422),
  (`RhoFloor.Track101.irregular_instance, 210, 10938039730443501279, 9829616030560156368, 18070364860371606344),
  (`RhoFloor.Track101.parity_qp, 479, 14739417794987447342, 9220198450540944562, 1767548596018270600),
  (`RhoFloor.Track101.polynomial_two, 108, 12345968778678289842, 7984695675866964834, 7855786516452551213),
  (`RhoFloor.Track101.jobs_model, 192, 4450883284952611042, 15285734499125164603, 17991787988237428723),
  (`RhoFloor.Track101.field_character, 140, 6234632939241535904, 3254687186608436065, 9825030064989643673),
  (`RhoFloor.Track101.board_size, 91, 15682867028992813681, 15782454576183722766, 4462514909542962159),
  (`RhoFloor.Track101.translation, 363, 4883742564920703537, 9965790057911206491, 12402578484871528993),
  (`RhoFloor.Track101.orthogonal, 263, 3415961894618790236, 15803607787038078132, 5040572047449991001),
  (`RhoFloor.Track101.fourier_injective, 204, 3911330401415171547, 12538752198712004956, 576185032546463245),
  (`RhoFloor.Track101.phase_graph, 464, 5387766082497988616, 3836312457557440843, 13255867173408413516),
  (`RhoFloor.Track101.uniform_sites, 96, 4887659679054847881, 15787889233868104372, 2244180030404816793),
  (`RhoFloor.Track101.direct_cost, 80, 9612434637366295071, 5695228386556666566, 8251435687715029152),
  (`RhoFloor.Track101.tuning, 291, 598619782988479647, 1239385572669830037, 11445305573407393138),
  (`RhoFloor.Track101.six_party, 704, 6763084340322474458, 14488851551483945454, 10628086347310708994),
  (`RhoFloor.Track101.minimum, 202, 13672530923672700845, 464787235084727299, 17261006634873364556),
  (`RhoFloor.Track101.optimal_value, 196, 13426287128487184716, 9499970931145516538, 8054899385804053305),
  (`RhoFloor.Track101.retune, 373, 11517153187833054095, 14846889845866586353, 8171244387605813328),
  (`RhoFloor.Track101.plane_edges, 284, 9639090459589679914, 16213826283732592352, 18414905265081319830),
  (`RhoFloor.Track101.plane_tight, 256, 204894690876861831, 16024258154138426444, 11362155143124783029),
  (`RhoFloor.Track101.relaxed_improvement, 175, 3059210632223757668, 16914916542139179808, 16646782781722890845),
  (`RhoFloor.Track101.linear_marks, 219, 9254763809915090760, 14899017354348145436, 8649227042030010848),
  (`RhoFloor.Track101.seed_family, 458, 15511930951434710926, 2392919323811523463, 8329000459336158243),
  (`RhoFloor.Track101.dyadic_pack, 235, 10459229907867030703, 11915665592676036553, 9572943268976315951),
  (`RhoFloor.Track101.mark_instance, 63, 3146710258980865379, 8293717918531429870, 15270874723773526784),
  (`RhoFloor.Track101.balanced_term, 308, 5734366180124408060, 6752163738961106500, 16224658641252814222),
  (`RhoFloor.Track101.protected_cut, 231, 4900308455181390178, 4442423462527585694, 2756737493613460590),
  (`RhoFloor.Track101.square_identity, 244, 9070458426611355986, 8799719812200663020, 6516257186552840057),
  (`RhoFloor.Track101.saturation, 327, 3576398423030842995, 6808654460974605910, 6346499224805972513),
  (`RhoFloor.Track101.group_width, 258, 15102175995232753632, 16188289827481801644, 10278921489721164608),
  (`RhoFloor.Track101.tight_distances, 185, 1750540940712923072, 952522735077634130, 8156061882309696767),
  (`RhoFloor.Track101.uniform_tangent, 235, 10265026407647981563, 13567312345004105113, 5672843370639353741),
  (`RhoFloor.Track101.equal_wires, 194, 17331496879013313467, 8632998229167780042, 11178964261299246510),
  (`RhoFloor.Track101.unequal_wires, 179, 2649602445695773229, 16107804600691863265, 7024584194938446692),
  (`RhoFloor.Track101.realized_groups, 797, 14039411419338410515, 16475033367993432684, 14023036782429360932),
  (`RhoFloor.Track101.retention_slack, 235, 12822878440655439917, 9838254677235311227, 1523532758464976075),
  (`RhoFloor.Track101.equal_slack, 150, 15170685957079997974, 4785137312538034391, 5565336779267706407),
  (`RhoFloor.Track101.realized_model, 209, 16987622382391190296, 13217059786819230239, 11337296047861440869),
  (`RhoFloor.Track101.elimination, 536, 13310880466458876949, 4821947289276215402, 14509349221093329970),
  (`RhoFloor.Track101.symmetric, 515, 10767655357819714820, 10230380147017384572, 14000464701854652338),
  (`RhoFloor.Track101.normalized_lower, 308, 13175778540136475431, 4611409128089696820, 1124967612657442424),
  (`RhoFloor.Track101.open_infimum, 463, 3803123793266022627, 4796818249352912593, 15994493100669252988),
  (`RhoFloor.Track101.sample_160, 207, 11369600987319635885, 18238026238539069753, 681740423095969073),
  (`RhoFloor.Track101.single_copy_barrier, 180, 16745270900688689432, 5731949299573942918, 6499862977408705677),
  (`RhoFloor.Track101.descriptor_count, 261, 18428148621888138935, 1119444070301025874, 12852393930610651613),
  (`RhoFloor.Track101.last_batch, 141, 2492685671326916718, 17205400834323160479, 1988125764246770909),
  (`RhoFloor.Track101.seed_cost, 112, 1850039014510946232, 10917765755802597708, 791392705511206087),
  (`RhoFloor.Track101.source_window, 164, 16485898702439582691, 6650298602241242237, 927506022920651715),
  (`RhoFloor.Track101.hard_gap, 188, 10751104136569572693, 7224894051141367965, 11403661364694134026),
  (`RhoFloor.Track101.from_original, 169, 180859263289821358, 3962678109153902935, 3026253435548119393),
  (`RhoFloor.Track101.explicit_lower_bound, 406, 17596490444250810275, 15432002080528587906, 5532075909504229299),
  (`RhoFloor.Track101.original_model, 138, 4422520980056693187, 9064269084143085084, 4252792301597254195),
  (`RhoFloor.Track101.endpoint_models, 199, 17519596655787622219, 6226113992323637389, 14882075630388970514),
  (`RhoFloor.Track101.next_fit, 129, 6197317515975641105, 5869804313422752388, 16793503310728523138),
  (`RhoFloor.Track101.bins_paid, 201, 10191028094416115198, 16466933035047344945, 2734664666855363667),
  (`RhoFloor.Track101.replica_stream, 154, 16704043834715480278, 16329205716203133324, 4222759883570336248),
  (`RhoFloor.Track101.stable_sort, 164, 8418864509045079913, 14623806421065750415, 10641977530774430666),
  (`RhoFloor.Track101.lifted_sort, 270, 4489213964876496892, 6212126243048856114, 17845343966568399278),
  (`RhoFloor.Track101.exact_extension, 268, 15878269527017964841, 18241397433164325224, 5119960488626466985),
  (`RhoFloor.Track101.packing_instance, 272, 10703106117055786785, 11314696452128448394, 8592584999639069694)]

-- The fresh runtime environment lacks printer extensions. Both passes check the
-- pairing above. During elaboration also reproduce the exact text with notation.
private def signatures (render : Bool) : Lean.MetaM Unit := Lean.withOptions
    (fun opts => ((opts.set `pp.maxSteps 500000).set `pp.deepTerms true).set `pp.explicit false) do
  let brief ← IO.FS.readFile "sketches/frontier_tracks/track101_seam20b_tree_parity_descent_and_p_predicate/BRIEF.md"
  let [_, stdout] := brief.splitOn "### Verbatim stdout\n\n```text\n"
    | throwError "Missing signature block"
  let [recorded, _] := stdout.splitOn "\n```"
    | throwError "Missing end of signature record"
  let info ← Lean.getConstInfo `RhoFloor.Track101.track101_master_capstone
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
  unless count == 120 && count == typePins.size && remaining.isEmpty do throwError "Incomplete signature comparison"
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

private def cap := `RhoFloor.Track101.track101_master_capstone
private def umbrella := `RhoFloor.Frontier.Track101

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
    if root == `main && !seen.contains n then
      throw (IO.userError s!"Unreachable audit declaration {n}")
    match consts.find? n with | some (.defnInfo _) | some (.opaqueInfo _) => pure () | _ => continue
    unless seen.contains n do throw (IO.userError s!"Unreachable definition {n}")
    count := count + 1
  unless count > 0 do throw (IO.userError s!"No kernel definitions for {root}")
  IO.println s!"PASS {count} kernel definitions reachable from {root}"

private def moduleSizes : Array (Name × Array Nat) := #[
  (`RhoFloor.Frontier.Track101, #[1,0,1,1,0,1,0]),
  (`RhoFloor.Frontier.Track101Certificate, #[11,0,11,9,0,9,0]),
  (`RhoFloor.Frontier.Track101Descent, #[27,4,31,15,0,21,4]),
  (`RhoFloor.Frontier.Track101Endpoint, #[27,9,36,7,1,15,9]),
  (`RhoFloor.Frontier.Track101Energy, #[13,23,36,13,0,13,23]),
  (`RhoFloor.Frontier.Track101Examples, #[8,1,9,8,0,8,1]),
  (`RhoFloor.Frontier.Track101Forest, #[19,3,22,13,0,15,3]),
  (`RhoFloor.Frontier.Track101Fourier, #[15,8,23,8,0,11,8]),
  (`RhoFloor.Frontier.Track101Metric, #[17,0,17,8,0,14,0]),
  (`RhoFloor.Frontier.Track101Packing, #[10,17,27,6,4,9,17]),
  (`RhoFloor.Frontier.Track101Retention, #[21,2,23,11,2,20,2]),
  (`RhoFloor.Frontier.Track101Schedule, #[24,3,27,7,1,18,3]),
  (`RhoFloor.Frontier.Track101Transfer, #[12,1,13,8,0,9,1]),
  (`RhoFloor.Frontier.Track101Transport, #[9,4,13,7,1,8,4])]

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
  unless roots.size == 289 && distinctNames.size == 289 do throwError "Kernel inventory changed"
  unless capSeen && expected.size == 120 do throwError "Unexpected component count"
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
    if entry.fileName.startsWith "Track101" && entry.fileName.endsWith ".lean" then
      mods := mods.push (Name.str `RhoFloor.Frontier (entry.fileName.dropEnd 5).toString)
  mods := mods.qsort fun a b => a.toString < b.toString
  let imports := mods.map fun m => ({ module := m, importAll := true } : Lean.Import)
  let env ← Lean.importModules imports {} (trustLevel := 0) (level := .private)
  let _ ← (audit mods).toIO { fileName := "Audit.lean", fileMap := default } { env := env }

-- Check the standalone program in the elaborator environment before --run imports the library.
run_cmd do
  -- Reparse from the entry point. Only whitespace and comments may separate it
  -- from this command, whose elaborator reference covers just the keyword.
  let some ranges ← findDeclarationRanges? ``main | throwError "Missing entry point range"
  let some pos := (← getRef).getPos? | throwError "Missing audit position"
  let some tail := (← getRef).getTailPos? | throwError "Missing audit tail"
  let source := (← getFileMap).source
  let env ← getEnv
  let input := Parser.mkInputContext source (← getFileName)
  let ctx : Parser.ParserModuleContext := { env, options := ← getOptions }
  let start := (← getFileMap).ofPosition ranges.range.pos
  let (entry, next, msgs) := Parser.parseCommand input ctx { pos := start } {}
  let (last, state, errors) := Parser.parseCommand input ctx next msgs
  unless !errors.hasErrors && entry.isOfKind ``Parser.Command.declaration &&
      last.isOfKind ``runCmd && last.getPos? == some pos && input.atEnd state.pos do
    throwError "Audit must immediately follow main and be the final command"
  let suffix := tail.extract source source.rawEndPos
  match Parser.runParserCategory env `term suffix with
  | .error msg => throwError "Expected a single final body {msg}"
  | .ok _ => pure ()
  liftTermElabM do
    signatures true
    leaves (Std.HashSet.ofArray (typePins.map Prod.fst))
  let locals := env.checked.get.constants.map₂.toList.map Prod.fst
  usedDefinitions env (Std.HashSet.ofList locals) `main
  main
