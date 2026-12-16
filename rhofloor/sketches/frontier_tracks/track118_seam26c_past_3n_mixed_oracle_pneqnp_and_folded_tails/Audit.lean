import Lean
import RhoFloor.Frontier.Track118

-- Dependency traversal and final parser check adapted from Tracks 116 and 117.
open Lean Meta Elab Command

run_cmd do
  if (← getFileMap).source.contains ("#ex" ++ "it") then
    throwError "Unexpected early exit"

private def umbrella := `RhoFloor.Frontier.Track118
private def cap := `RhoFloor.Track118.track118_master_capstone

private def inventory : Array (Name × Nat × Nat × UInt64) := #[
  (`RhoFloor.Frontier.Track118, 1, 0, 14094030670989909634),
  (`RhoFloor.Frontier.Track118Suffix, 39, 31, 16879346802025946292),
  (`RhoFloor.Frontier.Track118Mixed, 34, 27, 3054373499661667642),
  (`RhoFloor.Frontier.Track118Search, 41, 13, 18307999161320150980),
  (`RhoFloor.Frontier.Track118Separation, 42, 1, 13914921663342812268),
  (`RhoFloor.Frontier.Track118Static, 27, 12, 6101505477025677560),
  (`RhoFloor.Frontier.Track118Library, 12, 2, 10024097678196770732),
  (`RhoFloor.Frontier.Track118Rank, 57, 15, 9451454700841424163),
  (`RhoFloor.Frontier.Track118Support, 57, 15, 4808853687126744761),
  (`RhoFloor.Frontier.Track118Histogram, 18, 1, 17531717243317963965),
  (`RhoFloor.Frontier.Track118Parity, 75, 33, 15259079224242468296),
  (`RhoFloor.Frontier.Track118Fallback, 16, 9, 12008102199544313546),
  (`RhoFloor.Frontier.Track118Bootstrap, 31, 10, 6685150749247684486),
  (`RhoFloor.Frontier.Track118Frontier, 25, 12, 4841821957662924469),
  (`RhoFloor.Frontier.Track118Rates, 8, 0, 15174360313249455578),
  (`RhoFloor.Frontier.Track118Mass, 22, 11, 8271169199044861102),
  (`RhoFloor.Frontier.Track118Toeplitz, 24, 10, 3660452702658203495),
  (`RhoFloor.Frontier.Track118Shifts, 31, 11, 1419704230871922583),
  (`RhoFloor.Frontier.Track118Counting, 19, 10, 12374412280155960010),
  (`RhoFloor.Frontier.Track118Cover, 40, 12, 2206741048793244792)]

private def pins : Array (Name × UInt64 × UInt64 × UInt64) := #[
  (`RhoFloor.Track118.branch_bill, 11546322533210268506, 16843389576829888828, 1707345669),
  (`RhoFloor.Track118.mixed_identity, 16015687916125176953, 418527592483974983, 3731797791),
  (`RhoFloor.Track118.final_segment, 3161368888839477966, 13134462219118650685, 2318147592),
  (`RhoFloor.Track118.paid_suffix, 2075841227722366755, 15016901900762202501, 3002255033),
  (`RhoFloor.Track118.small_excess, 12032543526392563883, 10516371499438014544, 2324294505),
  (`RhoFloor.Track118.exposed_heads, 7164829501649466270, 2759002321480853298, 2021188402),
  (`RhoFloor.Track118.select_past_three, 11733080550036248940, 7372261847980756199, 2576106967),
  (`RhoFloor.Track118.menu_bits, 5432341889655575437, 16676604703287760097, 844204081),
  (`RhoFloor.Track118.eventual_room, 12378348623267816787, 2629971816468188262, 1698655448),
  (`RhoFloor.Track118.past_three, 17930083111452042631, 472900291732511390, 2343611944),
  (`RhoFloor.Track118.search_correct, 8841477151792533571, 3755889058503856457, 1606777892),
  (`RhoFloor.Track118.missing_word, 7884917126337428551, 14718332754916629846, 2081393032),
  (`RhoFloor.Track118.nested_search, 10717460687135174182, 10453625732697506291, 3778563023),
  (`RhoFloor.Track118.finite_slices, 17960509001746443307, 4618936081957506917, 277739422),
  (`RhoFloor.Track118.remove_advice, 15046721812608210203, 5730360061996299048, 48769685),
  (`RhoFloor.Track118.advice_size, 12727425615669013564, 8579503386276221856, 1661515165),
  (`RhoFloor.Track118.slice_hardwire, 5524882181902889103, 17884167567764308848, 1329570788),
  (`RhoFloor.Track118.slice_size, 11319576364113209422, 16962302581218538453, 2892541475),
  (`RhoFloor.Track118.cap_fit, 16557279297637579618, 6058969871489068001, 635244082),
  (`RhoFloor.Track118.dense_spacing, 9136779989921442455, 5513710512082616728, 743210567),
  (`RhoFloor.Track118.Compilation.base, 15244394394063737067, 12074577584091272461, 31372052),
  (`RhoFloor.Track118.Compilation.power, 12939492535538128550, 3300411859075591120, 3011879702),
  (`RhoFloor.Track118.Compilation.fits, 14913948444911005961, 15674123643328536276, 444126970),
  (`RhoFloor.Track118.Compilation.encodes, 10957506169084637562, 7888122349230797419, 1042804792),
  (`RhoFloor.Track118.Compilation.semantics, 12035080473981646541, 14770085138397692204, 3488361154),
  (`RhoFloor.Track118.Compilation.clock, 12903018177638496710, 12727715578640935548, 1978975986),
  (`RhoFloor.Track118.Compilation.writes, 15968325765284479692, 1240907346057135649, 4252600786),
  (`RhoFloor.Track118.scale_failure, 5434201186421155536, 12128214711938170955, 1096022740),
  (`RhoFloor.Track118.two_lengths, 9661428668529597252, 11143721165506574685, 1324768952),
  (`RhoFloor.Track118.containment_separates, 5143878079508615489, 1916725028208847889, 3970259957),
  (`RhoFloor.Track118.discovery_pins, 10376070687584284852, 9254280745431312254, 3504259609),
  (`RhoFloor.Track118.dfs_bound, 2493377487086829869, 8719570011257037738, 3623203724),
  (`RhoFloor.Track118.static_width, 14385925157519376068, 3737520192639040276, 2770444415),
  (`RhoFloor.Track118.quarter_image, 10875807123418855487, 1985322343241842498, 4047716180),
  (`RhoFloor.Track118.power_rounding, 15932954135516633846, 17200028671437290776, 4154145413),
  (`RhoFloor.Track118.static_kill, 10846595613058801648, 17330044388971344528, 1064937627),
  (`RhoFloor.Track118.coordinate_obstruction, 13140890353801067180, 13359201374779530740, 3987367418),
  (`RhoFloor.Track118.test_projection, 4798731135905880154, 14530875148084360412, 823550989),
  (`RhoFloor.Track118.packet_failure, 3952294734137613240, 3056525473620564251, 3296432377),
  (`RhoFloor.Track118.simultaneous_masks, 6115565647250278135, 18018704047332505993, 1858748851),
  (`RhoFloor.Track118.lift_packet, 7862540378221157792, 17007135953582944699, 3485356293),
  (`RhoFloor.Track118.library_price, 7903041503593279336, 5467601250393528647, 2392310459),
  (`RhoFloor.Track118.routed_depth, 14573982519121407300, 13380554410269308397, 2649003171),
  (`RhoFloor.Track118.routed_width, 16305183623696418239, 3360903458780744249, 1567500762),
  (`RhoFloor.Track118.Transform.shape, 2005968704462687645, 2049251217680040046, 3350796405),
  (`RhoFloor.Track118.Transform.loss, 16237146626507491276, 10815186229216740598, 3498220330),
  (`RhoFloor.Track118.Transform.choices, 17026151125885917653, 12230178201519769545, 1431637258),
  (`RhoFloor.Track118.Transform.root, 14990535323739045351, 6308343117929300156, 3075359597),
  (`RhoFloor.Track118.Transform.splitAt, 13406852781666934210, 10829731214396877235, 3454862102),
  (`RhoFloor.Track118.Transform.kernel, 6129790999673172914, 9530879066903198052, 3880099797),
  (`RhoFloor.Track118.tuple_count, 17720024854783476079, 11409609604030202906, 3333649824),
  (`RhoFloor.Track118.independent_columns, 3170889288623546336, 1060205319950494934, 521118975),
  (`RhoFloor.Track118.affine_prefix, 14018926755854626407, 18351377503071181091, 1076459907),
  (`RhoFloor.Track118.weight_recurrence, 8643437531690597456, 1698148920765013515, 476776236),
  (`RhoFloor.Track118.weight_bounds, 181229074594048515, 17316136294296249017, 3777460001),
  (`RhoFloor.Track118.descent_bound, 762946589329206765, 16804186404917617913, 3648379483),
  (`RhoFloor.Track118.avoid_ranks, 1179960134699840543, 1733076653034018706, 3523735431),
  (`RhoFloor.Track118.fixed_enumerator, 7547375111303835332, 17892240202368658967, 1625362381),
  (`RhoFloor.Track118.annihilator_count, 864833634179087433, 17476708719685289194, 4141168613),
  (`RhoFloor.Track118.available_ID, 333980853566525846, 13124384084383535191, 1215349700),
  (`RhoFloor.Track118.built_length, 6257118047947925642, 15484324531028166015, 2147342770),
  (`RhoFloor.Track118.unary_output, 14160976360138889929, 14225013841348276812, 540339163),
  (`RhoFloor.Track118.compress_history, 15650388344226705427, 1733267078981519069, 3831449987),
  (`RhoFloor.Track118.direct_history, 5425789599898604902, 4260378649281326500, 3310285194),
  (`RhoFloor.Track118.exact_support, 3907168961812728953, 7493725755046143601, 2505429141),
  (`RhoFloor.Track118.fallback_draw, 13402126450977489786, 17014977387166960248, 1183934075),
  (`RhoFloor.Track118.visible_prefix, 18417304281692433457, 1447256588559747719, 352105404),
  (`RhoFloor.Track118.charged_dp, 7631411562968203504, 3980722417597242254, 2816291508),
  (`RhoFloor.Track118.fallback_histogram, 621392459572998651, 6923695167462229886, 2440601834),
  (`RhoFloor.Track118.cone_sum, 16633614986942907162, 17419629999626825787, 3322112444),
  (`RhoFloor.Track118.cone_pins, 6718454189763732931, 15540793803111631819, 1822325850),
  (`RhoFloor.Track118.parity_upper, 7602832977616449081, 14664690155439357151, 694564092),
  (`RhoFloor.Track118.parity_lower, 2967730254938083623, 11011580116893735236, 2571113336),
  (`RhoFloor.Track118.finite_counterexample, 5361522383696210496, 5795179584162670625, 1081452741),
  (`RhoFloor.Track118.tape_bound, 12262286499132132193, 17519993600208040248, 648562244),
  (`RhoFloor.Track118.tape_mem, 12832541083566721905, 455350433624646976, 2459076636),
  (`RhoFloor.Track118.archive_bound, 5654972765686640858, 7752563363241988728, 714196113),
  (`RhoFloor.Track118.record_old, 73184422250848745, 7458848160858885519, 2738596469),
  (`RhoFloor.Track118.record_gate, 15602863450111698577, 12615800209293874115, 3376645294),
  (`RhoFloor.Track118.distinct_bound, 8964711063948270350, 3351353009835198535, 61570578),
  (`RhoFloor.Track118.dfs_encode, 2388407153721400912, 12522586139095743931, 2078969923),
  (`RhoFloor.Track118.binary_image, 9325456327847157970, 9950542994495217499, 2470514228),
  (`RhoFloor.Track118.unrestricted_kill, 13971790528179819773, 14131202546392095543, 2777441496),
  (`RhoFloor.Track118.factorial_budget, 6913421301914852171, 18341281885518684967, 2442588137),
  (`RhoFloor.Track118.rising_step, 10466640398860675909, 12374527600309205627, 2502048813),
  (`RhoFloor.Track118.rise_iterate, 5210560199253406826, 16498214666187318920, 1603771610),
  (`RhoFloor.Track118.rise_tail, 112441632776357581, 7381855279844341512, 3656913179),
  (`RhoFloor.Track118.charge_union, 7717780384487479122, 17919824405817849281, 2965267606),
  (`RhoFloor.Track118.projection_histories, 14424520680312654969, 4263152819654516038, 4138148673),
  (`RhoFloor.Track118.discarded_fallback, 12676826729658361004, 6315927567814810693, 551063111),
  (`RhoFloor.Track118.essential_law, 3516143677837692663, 12136481231575111683, 376309812),
  (`RhoFloor.Track118.independent_unfolding, 16852838644210998711, 8290224350494159003, 1783204748),
  (`RhoFloor.Track118.downward_quantile, 9344704448065832535, 18057727045548914147, 1457089811),
  (`RhoFloor.Track118.independent_product, 3464417511217608908, 11066324743034620870, 3251491590),
  (`RhoFloor.Track118.drift, 16094680851490134313, 298521431493262741, 3176208750),
  (`RhoFloor.Track118.perturb_square, 3174115801865208578, 10808421129088738436, 506405414),
  (`RhoFloor.Track118.barrier_step, 2060191390288418107, 4196623475365040805, 4161470787),
  (`RhoFloor.Track118.modular_bootstrap, 9687946348297152335, 484890320309273332, 845360648),
  (`RhoFloor.Track118.modular_markov, 7253739209798625339, 7602426833944887731, 3235549917),
  (`RhoFloor.Track118.thinning, 15497289275040230829, 1879815365563573674, 1623476349),
  (`RhoFloor.Track118.forced_levels, 3233260637783581996, 13031139874216997279, 301918071),
  (`RhoFloor.Track118.forced_interval, 17374296992823200358, 7002172822383827122, 1477175154),
  (`RhoFloor.Track118.controlling_zero, 9551107695486087212, 16296062316700830056, 4110481612),
  (`RhoFloor.Track118.collision_drift, 11458707751019024047, 13696557601081109277, 1065355179),
  (`RhoFloor.Track118.collision_square, 873172789496554573, 36414481524543324, 2289346749),
  (`RhoFloor.Track118.second_drift, 2760056064720797576, 17895437554954601321, 2015214372),
  (`RhoFloor.Track118.second_scale, 5596860528165664414, 11896479949215107284, 2160452379),
  (`RhoFloor.Track118.second_envelope, 4385360348987915040, 7798672567905251444, 74855150),
  (`RhoFloor.Track118.scaled_factor, 3084462289374772069, 4257610432180194957, 1135160349),
  (`RhoFloor.Track118.first_envelope, 11468534998993982271, 3165766044467666159, 3394485729),
  (`RhoFloor.Track118.visit_probability, 6688972321425901023, 5855743244656442059, 4237921945),
  (`RhoFloor.Track118.forced_visits, 6753125600370083710, 3462494132096593272, 3130993858),
  (`RhoFloor.Track118.dyadic_fallback, 7576648808050495477, 3087657554620641964, 1872565974),
  (`RhoFloor.Track118.fallback_upper, 4725393006282432520, 15416815143501284829, 609845293),
  (`RhoFloor.Track118.fallback_zero, 10079911952287431237, 2897093395131458516, 1906286747),
  (`RhoFloor.Track118.modular_upper, 12936679860542545973, 11630661996940936012, 252701396),
  (`RhoFloor.Track118.modular_zero, 14838533732594413855, 6328895629882502993, 2006647206),
  (`RhoFloor.Track118.recover_placement, 2204557646478061898, 12478179477694482656, 429123300),
  (`RhoFloor.Track118.placement_count, 7352736463243632779, 9111923976260246624, 3168161984),
  (`RhoFloor.Track118.layer_gain, 11838081696481252020, 2675156277875467805, 1920879105),
  (`RhoFloor.Track118.background_mass, 16640012048100669930, 12906123721710966737, 3888992039),
  (`RhoFloor.Track118.routing_obstruction, 13073799986970705882, 14258973479038031787, 531746977),
  (`RhoFloor.Track118.minimum_step, 8935613969425712388, 7874636553414166418, 2686443407),
  (`RhoFloor.Track118.accuracy_bits, 7856828575131393132, 3333120951856952304, 17706239),
  (`RhoFloor.Track118.walk_decay, 12401842856321364859, 10578578522119808265, 1734454282),
  (`RhoFloor.Track118.witness_price, 1885830872693245696, 9948229185769769059, 503533504),
  (`RhoFloor.Track118.rare_parent, 17336944100630696125, 10185034723731497089, 1130519842),
  (`RhoFloor.Track118.linear_floor, 14770804860065419020, 14450754641563342524, 2978303949),
  (`RhoFloor.Track118.toe_add, 8212875211367909700, 10337936899034684797, 2503788236),
  (`RhoFloor.Track118.toe_linear, 12507879275139995230, 8707153792249374954, 372480426),
  (`RhoFloor.Track118.toe_onto, 1578695421556536201, 1237458369366450950, 3268529044),
  (`RhoFloor.Track118.pair_uniform, 4845596074109918920, 3550887253394171868, 2264007299),
  (`RhoFloor.Track118.hash_misses, 1183842726315038717, 13264694089804774835, 3553794929),
  (`RhoFloor.Track118.variance_bound, 8392442193717481001, 10906284644772784854, 3572003238),
  (`RhoFloor.Track118.tower_start, 15840552546918159715, 6605617895313480909, 637733219),
  (`RhoFloor.Track118.tower_step, 15056469537469425584, 7088595829504398837, 3378668193),
  (`RhoFloor.Track118.field_bias, 14793277144102707033, 790208454236318826, 796261830),
  (`RhoFloor.Track118.fourier_shift, 10057474380145858660, 16633999044869907296, 2761496125),
  (`RhoFloor.Track118.shift_exponent, 1616382026647133482, 6059105649928030770, 988183752),
  (`RhoFloor.Track118.rounds_bound, 11292801094270737080, 3397292413053306822, 3650098088),
  (`RhoFloor.Track118.shift_seeds, 11571500260286625842, 6809907162857312026, 1770961229),
  (`RhoFloor.Track118.quantified_bits, 1000261640193733947, 7296625238797700295, 1903372262),
  (`RhoFloor.Track118.translate_cost, 9479069138542647631, 13582590729455524364, 2506305597),
  (`RhoFloor.Track118.covering_shifts, 755554166020502840, 7441787066478571750, 2624105736),
  (`RhoFloor.Track118.cover_sound, 2724900615127096640, 14743671339468493628, 3388684630),
  (`RhoFloor.Track118.estimate_factor, 1987844731405012247, 2906440252019449589, 1029790221),
  (`RhoFloor.Track118.three_calls, 14368258903990504868, 16339495554304874350, 1035081811),
  (`RhoFloor.Track118.conditional_count, 14991574536384876501, 13792278452192084375, 597177186),
  (`RhoFloor.Track118.long_increment, 14644583385043949712, 7014972655302180995, 2752682523),
  (`RhoFloor.Track118.one_sided_singleton, 6799263032909787162, 4037179348135420072, 1840066569),
  (`RhoFloor.Track118.dense_three, 10413728233123356799, 13109919395054597956, 2706468317),
  (`RhoFloor.Track118.collision_image, 5120197451039761301, 10887894645733428893, 1068776734),
  (`RhoFloor.Track118.toe_collision, 111958334225963604, 2133140675072136660, 1758401344),
  (`RhoFloor.Track118.few_collisions, 3177293599645251393, 8053866620398651968, 3515851691),
  (`RhoFloor.Track118.initial_cover, 15255314223109304519, 11562517751864043066, 3608151426),
  (`RhoFloor.Track118.quantified_cover, 5253847439500768615, 4899413952128528674, 2193463235),
  (`RhoFloor.Track118.valid_failures, 14995132919545198123, 5215227022457556691, 3739433892),
  (`RhoFloor.Track118.count_by_covers, 7277210828098967266, 11271890164597306862, 2142581754),
  (`RhoFloor.Track118.holes_fourier, 2039476725389797664, 9726261005462312865, 3236233968),
  (`RhoFloor.Track118.energy_sum, 4794888095232912234, 13582431192931792262, 1487558514),
  (`RhoFloor.Track118.character_indices, 6491616357673987560, 14955010376972303663, 786175843),
  (`RhoFloor.Track118.short_bias, 14233735144925427112, 11560948619936141928, 961547328),
  (`RhoFloor.Track118.improving_shift, 10447964696020922504, 24203767886297865, 1190831388),
  (`RhoFloor.Track118.shift_supply, 6883686975500601883, 1996067425099274030, 1304975311),
  (`RhoFloor.Track118.small_menus, 10578530649199267945, 14799686200769891024, 1966792155),
  (`RhoFloor.Track118.counting_family, 14750448741822516246, 6400168755538617561, 2649062249)]

private def render (n : Name) (ci : ConstantInfo) : MetaM String := withOptions
    (fun o => (((o.set `pp.maxSteps 500000).set `pp.deepTerms true).set `pp.explicit false).set `pp.width 10000) do
  let text := (← ppExpr ci.type).pretty 10000
  return s!"{n} : {text.replace "\n" " "}"

private def dependencies (printText : Bool) (env : Environment) (roots : Array Name) : IO Unit := do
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
  let target := if roots == #[cap] then 32953 else 33060
  unless seen.size == target do throw (IO.userError "Closure size changed")
  if printText then IO.println s!"Closure {seen.size} constants, assumptions {base.qsort Name.lt}"

private def checkProof (printText : Bool) (env : Environment) (source : Std.HashSet Name) : MetaM Unit := do
  let some ci := env.checked.get.constants.find? cap | throwError "Missing master"
  let some body := ci.value? true | throwError "Missing master body"
  unless hash ci.type == 4045277089 && hash body == 1326774914 do throwError "Master changed"
  let doc ← IO.FS.readFile "sketches/frontier_tracks/track118_seam26c_past_3n_mixed_oracle_pneqnp_and_folded_tails/TRACK118_BRIEF.md"
  let [_, tail] := doc.splitOn "## Ordered signatures\n\n```text\n" | throwError "Missing signatures"
  let [block, _] := tail.splitOn "\n```" | throwError "Signature terminator"
  let lines := (block.splitOn "\n").toArray
  unless lines.size == pins.size && source.size == pins.size && pins.size == 166 do
    throwError "Signature inventory {lines.size} / {source.size} / {pins.size}"
  let mut seen : Std.HashSet Name := {}
  let mut todo := #[(ci.type,body)]
  while !todo.isEmpty do
    let (ty,pf) := todo.back!
    todo := todo.pop
    if pf.isAppOfArity ``And.intro 4 then
      unless ty.isAppOfArity ``And 2 do throwError "Bad conjunction"
      todo := (todo.push (ty.appArg!,pf.appArg!)).push (ty.appFn!.appArg!,pf.appFn!.appArg!)
    else
      let .const n _ := pf | throwError "Expected direct proof"
      let some (want,sigHash,typeHash,proofHash) := pins[seen.size]? | throwError "Extra component"
      unless n == want && source.contains n && !seen.contains n do throwError "Wrong proof {n}"
      let some info := env.checked.get.constants.find? n | throwError "Missing component {n}"
      let some proof := info.value? true | throwError "Missing body {n}"
      unless ty == info.type && hash (reprStr info.type) == typeHash &&
          hash proof == proofHash && (← isDefEq ty (← inferType pf)) do
        throwError "Kernel type or proof mismatch {n}"
      let sig := lines[seen.size]!
      unless hash sig == sigHash do throwError "Signature mismatch {n}"
      if printText then
        unless (← render n info) == sig do throwError "Printer mismatch {n}"
      seen := seen.insert n
  unless seen.size == pins.size do throwError "Missing leaf"
  if printText then IO.println s!"PASS {seen.size} ordered signatures, kernel types, body hashes and direct proofs"

private def audit (printText : Bool) : MetaM Unit := do
  let env := (← getEnv).setExporting false
  let mods := inventory.map Prod.fst
  let mut roots := #[]
  let mut source : Std.HashSet Name := {}
  let mut names : Std.HashSet Name := {}
  let mut numPrivate := 0
  for (m,total,privCount,digest) in inventory do
    let some idx := env.getModuleIdx? m | throwError "Missing module {m}"
    let data := env.header.moduleData[idx.toNat]!
    unless data.constNames.size == total && data.constants.size == total &&
        (data.constNames.filter isPrivateName).size == privCount && hash data.constNames == digest do
      throwError "Module inventory changed {m}"
    numPrivate := numPrivate + privCount
    for n in data.constNames, ci in data.constants do
      let some other := env.checked.get.constants.find? n | throwError "Missing {n}"
      unless ci.type == other.type && ci.value? true == other.value? true do
        throwError "Inconsistent entries {n}"
      names := names.insert n
      match ci with
      | .defnInfo _ | .thmInfo _ | .inductInfo _ | .ctorInfo _ | .recInfo _ | .quotInfo _ => pure ()
      | _ => throwError "Unexpected module declaration {n}"
      let .thmInfo _ := ci | continue
      if !isPrivateName n && (Lean.declRangeExt.find? env n).isSome && n != cap then
        if source.contains n then throwError "Duplicate {n}"
        source := source.insert n
    roots := roots ++ data.constNames
  for m in env.header.moduleNames do
    if m.toString.startsWith umbrella.toString && !mods.contains m then throwError "Extra module {m}"
  for (n,_) in env.checked.get.constants do
    if (`RhoFloor.Track118).isPrefixOf (privateToUserName n) && !names.contains n then
      throwError "Outside inventory {n}"
  for (n,ci) in env.checked.get.constants.map₂.toList do
    match ci with
    | .defnInfo _ | .thmInfo _ | .inductInfo _ | .ctorInfo _ | .recInfo _ | .quotInfo _ => pure ()
    | _ => throwError "Unexpected local declaration {n}"
  unless mods.size == 20 && numPrivate == 235 &&
      roots.size == 619 && names.size == 619 && names.contains cap do
    throwError "Unexpected kernel inventory {roots.size} / {names.size}"
  if printText then IO.println s!"PASS {mods.size} modules, {names.size} declarations ({numPrivate} private)"
  checkProof printText env source
  dependencies printText env roots
  dependencies printText env #[cap]

def main : IO Unit := do
  Lean.initSearchPath (← Lean.findSysroot)
  let imports := inventory.map fun row => ({ module := row.1, importAll := true } : Lean.Import)
  let env ← Lean.importModules imports {} (trustLevel := 0) (level := .private)
  let _ ← (audit false).toIO { fileName := "Audit.lean", fileMap := default } { env := env }

run_cmd do
  let some pos := (← getRef).getPos? | throwError "Missing audit position"
  let some tail := (← getRef).getTailPos? | throwError "Missing audit end"
  let source := (← getFileMap).source
  let env ← getEnv
  let [before, _] := source.splitOn ("def " ++ "main : IO Unit") | throwError "Expected one main"
  let input := Parser.mkInputContext source (← getFileName)
  let ctx := { env := env, options := ← getOptions : Parser.ParserModuleContext }
  let (_, afterMain, errors) := Parser.parseCommand input ctx { pos := before.rawEndPos } {}
  unless !errors.hasErrors && afterMain.pos == pos do throwError "Interposed command"
  match Parser.runParserCategory env `term (tail.extract source source.rawEndPos) with
  | .error msg => throwError "Final body {msg}"
  | .ok _ => pure ()
  let (_, state, errs) := Parser.parseCommand input ctx { pos } {}
  unless !errs.hasErrors && input.atEnd state.pos do throwError "Trailing command"
  let _ ← (audit true).toIO { fileName := "Audit.lean", fileMap := default } { env := env }
  let stamp : UInt64 := 7999723539183697101
  let [front, tailText] := source.splitOn ("let stamp " ++ ": UInt64 := ")
    | throwError "Invalid source marker"
  let digest := hash (front ++ (tailText.dropWhile Char.isDigit).toString)
  unless digest == stamp do throwError "Audit source seal {digest}"
