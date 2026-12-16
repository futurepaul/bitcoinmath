import Lean
import RhoFloor.Frontier.Track103

-- Audit traversal and dual signature checks adapted from Tracks 101 and 102.
-- Ordered direct components. Pins include the rendered length, ordinary text,
-- fully explicit text and the complete constructor representation of the type.
private def typePins : Array (Lean.Name × Nat × UInt64 × UInt64 × UInt64) := #[
  (`RhoFloor.Track103.partition_count, 371, 18158073810570604673, 14053791222502565750, 7851274544079949335),
  (`RhoFloor.Track103.mean_separation, 505, 17221849346365450713, 1132020010493312909, 361216958039692122),
  (`RhoFloor.Track103.column_bound, 296, 202976362707947720, 14339003198893309332, 10602925008918320746),
  (`RhoFloor.Track103.two_coordinates, 365, 15811853732790809091, 11555885931942492548, 3383704612818662278),
  (`RhoFloor.Track103.obstruction, 510, 13477317322722960704, 2121043419205422517, 16375460427980860183),
  (`RhoFloor.Track103.repeat_barrier, 597, 12945764672576020882, 12664259567483832323, 15257596796921946428),
  (`RhoFloor.Track103.exponent_barrier, 102, 2302401765617340753, 3052260758509863779, 5578882095442435632),
  (`RhoFloor.Track103.from_quadratic, 769, 12818263409514081890, 13367341674778351005, 16502420393383182334),
  (`RhoFloor.Track103.compose_energy, 211, 15222386615101558145, 6705078432689120543, 5804617957348033567),
  (`RhoFloor.Track103.identity_history, 173, 13350471097983423931, 17479454235289131102, 12086366195237281355),
  (`RhoFloor.Track103.universal_proxy, 847, 5657307917825537386, 9802961324260060464, 17534269892881200765),
  (`RhoFloor.Track103.layout_energy, 587, 4164516536536106444, 13212404111379819740, 12359700276712646885),
  (`RhoFloor.Track103.weak_from_entropy, 525, 4903121532944556870, 3154586064134121547, 15700624530888281807),
  (`RhoFloor.Track103.growing_aspect, 178, 12818677555011879847, 12313191793981252992, 1106692900996437917),
  (`RhoFloor.Track103.two_group_masses, 457, 5206568838251966813, 6340882370886153346, 2459170573009225809),
  (`RhoFloor.Track103.repeat_instance, 346, 5498691224715815698, 6871701610907775717, 7555121229921535854),
  (`RhoFloor.Track103.ball_bill, 203, 9458649062668352906, 15692508025759769728, 2218070478042504315),
  (`RhoFloor.Track103.retention_cost, 143, 2741498210883022450, 15952247468823559518, 2661102890451631295),
  (`RhoFloor.Track103.public_clock, 376, 14025579962153203605, 12362989780435236168, 6361234086803771855),
  (`RhoFloor.Track103.unit_decay, 320, 13184201092755066249, 3417222193025236559, 7599913457841648609),
  (`RhoFloor.Track103.metadata, 172, 6875545322208824434, 7661922522607531281, 7382799825907457385),
  (`RhoFloor.Track103.coarse_exposure, 524, 4399365796418375410, 8591523335259350458, 16611802184303704728),
  (`RhoFloor.Track103.replica_amortization, 189, 6291396115868600834, 9886330190034096578, 13445239727942520613),
  (`RhoFloor.Track103.transport_cost, 516, 18403116786902745935, 6981377494483476936, 17147730010412899570),
  (`RhoFloor.Track103.clock_example, 449, 16020788896743370934, 8987137188523629128, 12053427741697746354),
  (`RhoFloor.Track103.coarea, 318, 3439276631336763279, 4232999473110863475, 11566194542165669436),
  (`RhoFloor.Track103.scalar_energy, 140, 4433173184102922637, 6554667682810170021, 9726392798688844416),
  (`RhoFloor.Track103.all_p_tail, 384, 17719622351007930360, 6396144597043485684, 5022227975359545204),
  (`RhoFloor.Track103.median_estimate, 213, 1764692701212264867, 12191352264483978196, 16622825399884615854),
  (`RhoFloor.Track103.upper_moment, 597, 4715406259069588011, 2711556369189292496, 11940473685641161375),
  (`RhoFloor.Track103.one_round, 839, 2992030441830051161, 3359153462014447902, 6329056700703398898),
  (`RhoFloor.Track103.gain_top, 121, 13795230930235415684, 16075401542282074226, 7090621695900789043),
  (`RhoFloor.Track103.gain_ceiling, 138, 4116806326437428683, 6093000957820231626, 9442170026995529200),
  (`RhoFloor.Track103.hard_gap, 200, 14240669874693050975, 3934268551333297615, 9589201688853613587),
  (`RhoFloor.Track103.descent, 302, 5800300475597519779, 4064647993945778864, 14294928887176408415),
  (`RhoFloor.Track103.joined_lower, 776, 5034323812455051322, 5371465093918201202, 2506925246623297905),
  (`RhoFloor.Track103.replica_window, 191, 1690867173753306818, 12097664002410853772, 5398425382444731268),
  (`RhoFloor.Track103.descent_model, 168, 5107966865538315904, 8990673991970700007, 3264218643621472449),
  (`RhoFloor.Track103.atom_cap, 184, 9207082435772176869, 4067606741794373568, 14311146149504027540),
  (`RhoFloor.Track103.entropy_max, 181, 5893364060341672715, 4654368309176914890, 725711834918180767),
  (`RhoFloor.Track103.conditional_entropy, 401, 1924330610481014897, 3975426107597022243, 17851295029660464702),
  (`RhoFloor.Track103.capped_space, 254, 11694703726511903708, 13410789442765496770, 9799029473342987436),
  (`RhoFloor.Track103.table_game, 484, 13124859321223749036, 10508791138334415583, 6339468011226107344),
  (`RhoFloor.Track103.cheap_half, 224, 5797030684965974875, 17663791514263669171, 18331441401783549183),
  (`RhoFloor.Track103.simultaneous_moments, 277, 16271002090157259023, 17491766030147604314, 7693729619427780548),
  (`RhoFloor.Track103.next_hit, 283, 42252830746487079, 3429494645424929597, 14910565931104053811),
  (`RhoFloor.Track103.hit_count, 272, 1057708082343409001, 18366988646853725138, 14995180955209268807),
  (`RhoFloor.Track103.choose_estimate, 91, 4862140246817037313, 17668929392762796612, 7069916408798399097),
  (`RhoFloor.Track103.union_estimate, 144, 11500867829677160843, 17538267286894768088, 6088994658348622395),
  (`RhoFloor.Track103.exceptions_count, 305, 12698544590012327758, 11713099971899146116, 4185445634854504970),
  (`RhoFloor.Track103.expansion_exists, 143, 4430501120449265055, 2005091294144183000, 15107919185793114534),
  (`RhoFloor.Track103.transport, 357, 2518380254335428260, 2771416256816011269, 9246339557775175381),
  (`RhoFloor.Track103.translation_total, 164, 11321856001528053383, 6432820735252660411, 8138602258722011779),
  (`RhoFloor.Track103.common_center, 197, 3359629064863869925, 14492815532703922871, 14450073125913933564),
  (`RhoFloor.Track103.exterior_ceiling, 551, 10911871033812543305, 11236624967275266158, 14012295733266353719),
  (`RhoFloor.Track103.aggregate, 271, 10057828754025582639, 15627920203638009627, 5983647382775829976),
  (`RhoFloor.Track103.fractional_bill, 562, 6739663793596847504, 3744251712637173343, 14834059051529299169),
  (`RhoFloor.Track103.cut_tensor, 431, 376559463128217106, 4580268285434804073, 7606867943947279663),
  (`RhoFloor.Track103.log_two_interval, 97, 17883792460148308364, 8134850555713519795, 13988726950913869961),
  (`RhoFloor.Track103.contact_interval, 137, 6605440466929642564, 4524625730885380977, 4058658857446384865),
  (`RhoFloor.Track103.forest_floor, 131, 3288090279357954726, 17114190260566654070, 414562416148007823),
  (`RhoFloor.Track103.two_group_floor, 139, 14521015828130356974, 15285443861951493618, 195890300786040424),
  (`RhoFloor.Track103.point_law, 160, 1115358729945595360, 1555046697392813042, 6443450336856929387),
  (`RhoFloor.Track103.law_space, 191, 8535532566608330654, 9753546807220437321, 1232821276272713944),
  (`RhoFloor.Track103.game, 714, 12192773998472676030, 12034211141892596403, 16498922461685075467),
  (`RhoFloor.Track103.layout_minimax, 304, 12566044857488232950, 15333070394793516381, 17876448832239473124),
  (`RhoFloor.Track103.proportional, 310, 17396036075739393334, 1045584640093442044, 5980022974485826406),
  (`RhoFloor.Track103.two_groups, 225, 9224346786236985600, 2308789501069261065, 4149132205902147755),
  (`RhoFloor.Track103.weighted_pullback, 291, 17536509976508355003, 16247788231146365520, 7022622740376647005),
  (`RhoFloor.Track103.cancel_letter, 155, 6510031120109905614, 12150281676785661513, 2026084289154272565),
  (`RhoFloor.Track103.word_swap, 215, 1074823923240277404, 8711348244899617566, 4139507963817716178),
  (`RhoFloor.Track103.free_ball, 152, 7269318692853939542, 11346457753428708555, 14641132688805626336),
  (`RhoFloor.Track103.regular_inputs, 145, 15394321793344159192, 12890604913168226897, 10966932267247785431),
  (`RhoFloor.Track103.forest_count, 244, 12205140421292373063, 3262949024074992035, 8474338961142645821),
  (`RhoFloor.Track103.upper_half, 204, 1336988792741581268, 14395822939570464006, 7247943354607935125),
  (`RhoFloor.Track103.matching_power, 751, 15925411400217831123, 14209414796399732978, 17994517934610364232),
  (`RhoFloor.Track103.path_radius, 324, 11793333773705015336, 5513884010760594785, 18032937952530008787),
  (`RhoFloor.Track103.four_site_game, 348, 5815068612867798291, 1569132237295413515, 9264413499874077548),
  (`RhoFloor.Track103.normalize_table, 482, 7434883199325621183, 9320036176361077417, 8418397227656046638),
  (`RhoFloor.Track103.no_ports_separation, 1283, 3017097501029436145, 7337550911872699893, 11356390503234024966),
  (`RhoFloor.Track103.separation_scale, 105, 3237406450372017203, 5050647452236452361, 17210478411342090628),
  (`RhoFloor.Track103.weak_equivalence, 601, 13949997767272874964, 13476737348709745122, 15213644778139076070),
  (`RhoFloor.Track103.atom_example, 204, 11761442430760236106, 14049989638028443337, 4128309602153132837),
  (`RhoFloor.Track103.fixed_shape, 157, 1755506429155334044, 16091371792438703941, 12124336091714543614),
  (`RhoFloor.Track103.dense_fiber, 137, 10247100936516286822, 13096469797843469632, 13363830906717550057),
  (`RhoFloor.Track103.copies_absolute, 313, 3870382645840042600, 1317159559474786062, 8728036141247442691),
  (`RhoFloor.Track103.padding_range, 113, 17315519515927401567, 7177840249064340453, 1856109165978561729),
  (`RhoFloor.Track103.fixed_budget, 338, 12928474630682259458, 10448800587484943195, 14128667797142561143),
  (`RhoFloor.Track103.aspect_threshold, 198, 3337848946865508612, 6444107445674096664, 16270007288670857442),
  (`RhoFloor.Track103.am_gm_bill, 90, 11351231035718909078, 5636026856764827719, 12625788227011832683),
  (`RhoFloor.Track103.dense_obstruction, 214, 12373772728240134266, 494306547968301041, 737255396648055154),
  (`RhoFloor.Track103.rectangular_example, 133, 1499793075282278792, 9335817369794809009, 18200688227798421971),
  (`RhoFloor.Track103.unpack_label, 174, 15209427955039364313, 15951454300817092282, 8598016961357663420),
  (`RhoFloor.Track103.binary_field, 86, 17191289702738104201, 3872397646142893915, 17492249621892170526),
  (`RhoFloor.Track103.unique_residue, 170, 13198550776646429895, 13566501191645196721, 14643908057111615963),
  (`RhoFloor.Track103.connected_tags, 229, 6444822282533390387, 10225326731568704450, 15083875125578382527),
  (`RhoFloor.Track103.coarse_identity, 524, 1884988732265245246, 18075162622528838743, 14105893465779675999),
  (`RhoFloor.Track103.padded_width, 233, 3942992668912623695, 11139560812030605597, 8551963770183487271),
  (`RhoFloor.Track103.cell_energy, 376, 5627448377514359902, 6010755765743461936, 3772650211175694433),
  (`RhoFloor.Track103.unit_split, 158, 3325446368307490285, 5606959367226521306, 16129137113223522194),
  (`RhoFloor.Track103.rounding_layer, 213, 7028509107011272766, 14258688973497946292, 11214664667817268531),
  (`RhoFloor.Track103.checked_cells, 1660, 782244490515088290, 4017245507712959567, 15911121060935823322),
  (`RhoFloor.Track103.coarse_model, 420, 2287548062177820868, 9545120920014539712, 2490219376125181029),
  (`RhoFloor.Track103.maximizing, 169, 9878240455322320483, 5781486836345820394, 13230703616128227121),
  (`RhoFloor.Track103.common_batch, 270, 5287660842749937317, 10974644567806325123, 15571612910142324062),
  (`RhoFloor.Track103.search_nonempty, 98, 13154246359749457256, 9723903172460005292, 6803007660679136905),
  (`RhoFloor.Track103.sufficient_threshold, 501, 2450175008396431859, 12828114675577564341, 9460062280495699213),
  (`RhoFloor.Track103.book_floor, 125, 2434759776124348523, 1463267417979239259, 16072835928154765547),
  (`RhoFloor.Track103.super_polylog, 180, 9409600524465608291, 4286860719568239654, 9211518319554613405),
  (`RhoFloor.Track103.clog_bound, 99, 6105334404562727071, 6749834582696042072, 12187496935691428110),
  (`RhoFloor.Track103.subpower, 281, 1911322872552907120, 15010166895831660348, 1846527936220283504),
  (`RhoFloor.Track103.direct_sum_size, 106, 15061099717475243480, 15386943223665681796, 18071667779476287619),
  (`RhoFloor.Track103.tiling_ratio, 144, 3694780402152681858, 173554806884396161, 17422644349783203294),
  (`RhoFloor.Track103.subsequence_criterion, 1323, 11657614899557219779, 13215437913937080728, 4514531279042301292),
  (`RhoFloor.Track103.triangular_feedback, 212, 398626801152734997, 15538740203820916937, 17367935889855158652),
  (`RhoFloor.Track103.constant_matrix_model, 136, 16167406784285084491, 9620205587006406964, 8441368369232975506)]

-- The fresh runtime environment lacks printer extensions. Both passes check the
-- pairing above. During elaboration also reproduce the exact text with notation.
private def signatures (render : Bool) : Lean.MetaM Unit := Lean.withOptions
    (fun opts => ((opts.set `pp.maxSteps 500000).set `pp.deepTerms true).set `pp.explicit false) do
  let brief ← IO.FS.readFile "sketches/frontier_tracks/track103_seam21b_lp_sqrtlog_highgirth_and_coarse_p/BRIEF.md"
  let [_, stdout] := brief.splitOn "### Verbatim stdout\n\n```text\n"
    | throwError "Missing signature block"
  let [recorded, _] := stdout.splitOn "\n```"
    | throwError "Missing end of signature record"
  let info ← Lean.getConstInfo `RhoFloor.Track103.track103_master_capstone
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
  unless count == 116 && count == typePins.size && remaining.isEmpty do throwError "Incomplete signature comparison"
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

private def cap := `RhoFloor.Track103.track103_master_capstone
private def umbrella := `RhoFloor.Frontier.Track103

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
  (`RhoFloor.Frontier.Track103, #[1,0,1,1,0,1,0]),
  (`RhoFloor.Frontier.Track103Backward, #[19,4,23,10,0,14,4]),
  (`RhoFloor.Frontier.Track103Bridge, #[9,5,14,7,0,8,5]),
  (`RhoFloor.Frontier.Track103Clock, #[11,0,11,8,0,10,0]),
  (`RhoFloor.Frontier.Track103Coarea, #[7,10,17,5,0,6,10]),
  (`RhoFloor.Frontier.Track103Descent, #[12,0,12,8,0,9,0]),
  (`RhoFloor.Frontier.Track103Entropy, #[13,6,19,7,0,9,6]),
  (`RhoFloor.Frontier.Track103Expansion, #[10,14,24,6,0,7,14]),
  (`RhoFloor.Frontier.Track103Exterior, #[7,1,8,7,0,7,1]),
  (`RhoFloor.Frontier.Track103Floor, #[8,0,8,4,0,7,0]),
  (`RhoFloor.Frontier.Track103Game, #[8,15,23,7,0,7,15]),
  (`RhoFloor.Frontier.Track103Girth, #[16,21,37,5,0,11,21]),
  (`RhoFloor.Frontier.Track103Moments, #[4,1,5,4,0,4,1]),
  (`RhoFloor.Frontier.Track103Ports, #[11,0,11,5,0,8,0]),
  (`RhoFloor.Frontier.Track103Rectangles, #[16,9,25,9,0,13,9]),
  (`RhoFloor.Frontier.Track103Residues, #[15,11,26,11,0,12,11]),
  (`RhoFloor.Frontier.Track103Threshold, #[17,5,22,8,0,12,5]),
  (`RhoFloor.Frontier.Track103Transfer, #[8,6,14,5,0,5,6])]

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
  unless roots.size == 300 && distinctNames.size == 300 do throwError "Kernel inventory changed"
  unless capSeen && expected.size == 116 do throwError "Unexpected component count"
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

run_cmd liftTermElabM do
  signatures true

run_cmd liftTermElabM do
  leaves (Std.HashSet.ofArray (typePins.map Prod.fst))

private def moduleList : IO (Array Name) := do
  Lean.initSearchPath (← Lean.findSysroot)
  let mut mods := #[]
  for entry in ← System.FilePath.readDir "RhoFloor/Frontier" do
    if entry.fileName.startsWith "Track103" && entry.fileName.endsWith ".lean" then
      mods := mods.push (Name.str `RhoFloor.Frontier (entry.fileName.dropEnd 5).toString)
  mods := mods.qsort fun a b => a.toString < b.toString
  return mods

def main : IO Unit := do
  let mods ← moduleList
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
  let [before, _] := source.splitOn ("def " ++ "main : IO Unit") | throwError "Expected one main"
  let inputMain := Parser.mkInputContext source (← getFileName)
  let (_, afterMain, mainErrors) := Parser.parseCommand inputMain
    { env := env, options := ← getOptions } { pos := before.rawEndPos } {}
  unless !mainErrors.hasErrors && afterMain.pos == pos do throwError "Unexpected command after main"
  match Parser.runParserCategory env `term suffix with
  | .error msg => throwError "Expected a single final body {msg}"
  | .ok _ => pure ()
  let input := Parser.mkInputContext source (← getFileName)
  let (_, state, errors) := Parser.parseCommand input { env := ← getEnv, options := ← getOptions } { pos } {}
  unless !errors.hasErrors && input.atEnd state.pos do
    throwError "Audit must be the final command"
  let locals := env.checked.get.constants.map₂.toList.map Prod.fst
  usedDefinitions env (Std.HashSet.ofList locals) `main
  let mods ← moduleList
  let _ ← (audit mods).toIO { fileName := "Audit.lean", fileMap := default } { env := env }
