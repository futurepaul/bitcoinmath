import Lean
import RhoFloor.Frontier.Track116

-- Dependency traversal and final parser check adapted from Tracks 111 and 114.
open Lean Meta Elab Command

run_cmd do
  if (← getFileMap).source.contains ("#ex" ++ "it") then
    throwError "Unexpected early exit"

private def umbrella := `RhoFloor.Frontier.Track116
private def cap := `RhoFloor.Track116.track116_master_capstone

private def inventory : Array (Name × Nat × Nat × UInt64) := #[
  (`RhoFloor.Frontier.Track116, 1, 0, 13447711336886056385),
  (`RhoFloor.Frontier.Track116Graph, 16, 5, 13505197196916684828),
  (`RhoFloor.Frontier.Track116Growth, 29, 17, 11480806378668896371),
  (`RhoFloor.Frontier.Track116Contraction, 14, 9, 14054548800711805188),
  (`RhoFloor.Frontier.Track116Entropy, 13, 8, 16600235009353361911),
  (`RhoFloor.Frontier.Track116Selection, 18, 11, 16039680498557236921),
  (`RhoFloor.Frontier.Track116Branches, 10, 6, 3780818275930911826),
  (`RhoFloor.Frontier.Track116Intervention, 9, 0, 16317722106379054638),
  (`RhoFloor.Frontier.Track116Pieces, 35, 10, 3980247005064364643),
  (`RhoFloor.Frontier.Track116Menu, 17, 8, 9877634869706020587),
  (`RhoFloor.Frontier.Track116Labels, 27, 9, 3298711316129433447),
  (`RhoFloor.Frontier.Track116Diagonal, 50, 8, 7423958046281351730),
  (`RhoFloor.Frontier.Track116Storage, 30, 16, 11322548042943581113),
  (`RhoFloor.Frontier.Track116Crossings, 20, 11, 11591990319235130170),
  (`RhoFloor.Frontier.Track116Singleton, 37, 4, 7209070326423242027),
  (`RhoFloor.Frontier.Track116Orders, 16, 8, 3109267827385695872),
  (`RhoFloor.Frontier.Track116Static, 22, 10, 12910402954112646930),
  (`RhoFloor.Frontier.Track116Sampler, 22, 10, 16764664465070815850),
  (`RhoFloor.Frontier.Track116TwoSlot, 21, 5, 5535769225420642188),
  (`RhoFloor.Frontier.Track116Exposure, 17, 4, 14474192275163814552),
  (`RhoFloor.Frontier.Track116Tails, 22, 8, 12360030070532330161),
  (`RhoFloor.Frontier.Track116Histograms, 16, 5, 1578403719358587525),
  (`RhoFloor.Frontier.Track116Consequences, 13, 2, 847608279127012812),
  (`RhoFloor.Frontier.Track116Endpoints, 15, 8, 5753570041200260619),
  (`RhoFloor.Frontier.Track116Memo, 30, 6, 14440579223287758319),
  (`RhoFloor.Frontier.Track116Population, 15, 7, 938070251789895105),
  (`RhoFloor.Frontier.Track116Width, 16, 13, 11419933546205531263)]

private def pins : Array (Name × UInt64 × UInt64 × UInt64) := #[
  (`RhoFloor.Track116.ends_mono, 2452966841516113388, 6441386213579392647, 2802066478),
  (`RhoFloor.Track116.ends_union, 16293719611522645408, 7430287867223451926, 1665805077),
  (`RhoFloor.Track116.ends_size, 13086988634313868636, 11119014789185485868, 3189999257),
  (`RhoFloor.Track116.tree_step, 16110015477189862519, 12980951408935856275, 2912279834),
  (`RhoFloor.Track116.tree_ball, 14985162467522861180, 118769745690496784, 4021118702),
  (`RhoFloor.Track116.dense_core, 1898717377784172374, 12927700712781959572, 4103956806),
  (`RhoFloor.Track116.local_surplus, 140380929269557305, 6077321764778834652, 618539552),
  (`RhoFloor.Track116.ball_tree, 2249367679558080060, 3395734108435231554, 1099422023),
  (`RhoFloor.Track116.growth_blocks, 7829806932791047603, 16270880366521713213, 1958625414),
  (`RhoFloor.Track116.small_surplus, 8971004189353346681, 3263738238524635855, 1471676201),
  (`RhoFloor.Track116.lifting, 8154603358190356158, 4754112624640220741, 552860338),
  (`RhoFloor.Track116.accumulate, 12822767857064760728, 18110406606961166985, 1493838745),
  (`RhoFloor.Track116.graph_lemma, 17611898380334729057, 5690354883630197336, 1488920145),
  (`RhoFloor.Track116.weight_convex, 1568378081752681675, 17030062639305297783, 4126959340),
  (`RhoFloor.Track116.jensen_degree, 3317702577741511685, 17979614732993333294, 472422066),
  (`RhoFloor.Track116.stationary, 3746560172280638611, 11155217664473570936, 3951414359),
  (`RhoFloor.Track116.support_entropy, 6573340032822864485, 5113184542057209337, 3423532462),
  (`RhoFloor.Track116.entropy_chain, 12764537005771748313, 1881464053733311785, 3008728304),
  (`RhoFloor.Track116.representatives, 6409994195482596433, 5983865583912694395, 1801773817),
  (`RhoFloor.Track116.repeated_reads, 14403910037660107553, 9026791036615911472, 2231482387),
  (`RhoFloor.Track116.branch_excess, 2268640989725256071, 2440854749372484339, 3335717934),
  (`RhoFloor.Track116.outside_count, 14229055043448253454, 16874107531570926660, 1754117593),
  (`RhoFloor.Track116.graph_window, 61387724306075457, 3782858303557290589, 226909040),
  (`RhoFloor.Track116.select_window, 1497485435864436853, 5898288810589431623, 2704420633),
  (`RhoFloor.Track116.exact_incidence, 10723941651332323378, 14254649851395319385, 3494170772),
  (`RhoFloor.Track116.nullary_value, 5068977671367461245, 9419064251786913704, 3216016452),
  (`RhoFloor.Track116.restrict_injective, 6152864369476801956, 16884696955302483086, 3359839517),
  (`RhoFloor.Track116.heaviest, 5731217482482010291, 17643535425329119299, 689501317),
  (`RhoFloor.Track116.head_intervention, 6992085272372873217, 15172664857214577903, 149027487),
  (`RhoFloor.Track116.taps_iff, 8418000176195513903, 3786125467738322349, 1237774294),
  (`RhoFloor.Track116.links_iff, 11573532283304511351, 6032990884980695313, 2740076815),
  (`RhoFloor.Track116.named_leaf_cost, 4865137577331917134, 10521263818597797406, 3911263909),
  (`RhoFloor.Track116.piece_partition, 6466746117014748413, 18373622578188581607, 3805990120),
  (`RhoFloor.Track116.formula_local, 15054964488686718757, 15896573538496825954, 1267322865),
  (`RhoFloor.Track116.substitution, 14989026724413105954, 7133327448591306852, 3409142828),
  (`RhoFloor.Track116.pack, 8440287382665878396, 6113316772262846393, 3064653646),
  (`RhoFloor.Track116.menu_count, 3593823825982174985, 1196203338362649389, 1070609382),
  (`RhoFloor.Track116.menu_recovery, 17924995208360335987, 3524529648775229883, 2873540575),
  (`RhoFloor.Track116.weight_split, 14518578962415734012, 9605587163231096207, 3599657564),
  (`RhoFloor.Track116.mass_split, 15173373141312355370, 3847038120901622596, 971496261),
  (`RhoFloor.Track116.label_correct, 14863311826410843367, 474806476511496368, 1685783746),
  (`RhoFloor.Track116.avoids, 7161219719782937699, 9276190235657958012, 453785164),
  (`RhoFloor.Track116.pruned_identity, 6498298201863437508, 11055363385365217015, 655207153),
  (`RhoFloor.Track116.uniform_price, 2976997269459040027, 10725833443037811220, 2905521907),
  (`RhoFloor.Track116.large_penalty, 5699011389951007008, 2606960634879580138, 2520053269),
  (`RhoFloor.Track116.one_machine, 3331933331012466612, 4716149019246184034, 921273235),
  (`RhoFloor.Track116.sublinear_cut, 960778733726321307, 11924414581224200425, 1763453758),
  (`RhoFloor.Track116.coordinate_hitting, 10533968812530543890, 13796302478240203, 2230852030),
  (`RhoFloor.Track116.fresh_coordinate, 9636005305655001415, 9862946157454952408, 2517081338),
  (`RhoFloor.Track116.commitment_margin, 10345125788301594800, 1858062435354866251, 4179596626),
  (`RhoFloor.Track116.erased_sum, 704998734524917898, 17557651611704704672, 2901002213),
  (`RhoFloor.Track116.price_one, 349070058809967472, 5476711992701933767, 431397533),
  (`RhoFloor.Track116.tower_columns, 15589117015226766202, 1794082452462922669, 527452355),
  (`RhoFloor.Track116.tower_ratio, 11907267857690817491, 2066870744368164079, 2165091048),
  (`RhoFloor.Track116.tower_eight, 12057358395406044488, 11595419977317769384, 1752539533),
  (`RhoFloor.Track116.clock_room, 6465225024062176073, 8680407026451132682, 1927222095),
  (`RhoFloor.Track116.crossing_bill, 10574742894462696469, 3415447271024791569, 2957258625),
  (`RhoFloor.Track116.gaps, 11557955077635898671, 11072377693876426688, 872870551),
  (`RhoFloor.Track116.free_crossing, 981561494500683625, 1801193879314651248, 4088693535),
  (`RhoFloor.Track116.wire_stops, 16117248973141865591, 5712949615272723331, 1860728035),
  (`RhoFloor.Track116.affine_reuse, 7172910410493606333, 2257239698086901041, 2938872467),
  (`RhoFloor.Track116.vector_count, 3608998789241163316, 9342701620488395962, 2298418722),
  (`RhoFloor.Track116.scale_bills, 2727130355792171027, 4118862329925468199, 3535151899),
  (`RhoFloor.Track116.fits_step, 11878913323691557442, 10612285627855759588, 3922923422),
  (`RhoFloor.Track116.box_split, 12935887663372343595, 14181129568632028648, 893946287),
  (`RhoFloor.Track116.combined_split, 17786914332148116241, 5067410314112011225, 2942839148),
  (`RhoFloor.Track116.initial_box, 2903918215411840722, 10646682449460942558, 1254357323),
  (`RhoFloor.Track116.counted, 14832124478913345965, 11208498306238674750, 3944740290),
  (`RhoFloor.Track116.fixed_orders, 2908532303062756845, 9355064629878893186, 285235110),
  (`RhoFloor.Track116.uniform_families, 877620681268408474, 736177409723349827, 314349360),
  (`RhoFloor.Track116.sorted_order, 17912848452337599769, 13328108636482539791, 2180895539),
  (`RhoFloor.Track116.only_mixed, 5376518476145243075, 6751457253158228267, 2498483847),
  (`RhoFloor.Track116.adaptive_zero, 1390705828825965440, 17339104596645631878, 390615652),
  (`RhoFloor.Track116.power_ratio, 13546959904548319689, 14394380218068688736, 3684951022),
  (`RhoFloor.Track116.no_common_order, 14447936924120476456, 10249281362513576908, 1361309406),
  (`RhoFloor.Track116.strict_enlargement, 4422737775828883214, 2141909256128637673, 2313013091),
  (`RhoFloor.Track116.discovery, 13242780240979183668, 1132026902548672558, 3997545104),
  (`RhoFloor.Track116.local_description, 16140381132495926789, 5470466088727118582, 75063110),
  (`RhoFloor.Track116.long_block, 1549766847830953416, 12954020519027020192, 3957038754),
  (`RhoFloor.Track116.pointer_bound, 10272210939295919958, 16082653214725974752, 2028461329),
  (`RhoFloor.Track116.discovery_ceiling, 1995364567437604293, 12013235619400774252, 413366201),
  (`RhoFloor.Track116.static_gap, 11824888930147536013, 5257343489129564518, 2111227815),
  (`RhoFloor.Track116.pointer_scale, 7662414602233016744, 1011546020681523793, 1724887275),
  (`RhoFloor.Track116.grouped_lookup, 16945630022852015563, 18441527332916212673, 2569094481),
  (`RhoFloor.Track116.depth_four_price, 6335786448523225478, 14243472856341809119, 1414886029),
  (`RhoFloor.Track116.two_placements, 13396555669736388994, 3363910702448048342, 424904459),
  (`RhoFloor.Track116.product_obstruction, 14798005769911720742, 13671051951067378576, 1058766157),
  (`RhoFloor.Track116.kernel_products, 8912280048021811267, 2243297476450214380, 1903776755),
  (`RhoFloor.Track116.kernel_translation, 12793778310922048547, 13677661889781120534, 621773403),
  (`RhoFloor.Track116.raw_obstruction, 18370733374161404098, 18100292675466704037, 2427405478),
  (`RhoFloor.Track116.raw_three_quarters, 3053291444843839182, 10132773681958324135, 1059482288),
  (`RhoFloor.Track116.bank_legal, 2649472330222789880, 13991895127339687320, 2241206388),
  (`RhoFloor.Track116.dual_size, 16052144624527264191, 18179630171774791433, 1064057870),
  (`RhoFloor.Track116.break_bank, 375889518873559042, 14403878988645840765, 3004276182),
  (`RhoFloor.Track116.toy_retained, 17632375850707920386, 5424577137856158145, 1474060319),
  (`RhoFloor.Track116.toy_fallback, 713579330074052746, 16903776390779250232, 2788965220),
  (`RhoFloor.Track116.toy_modular, 7362903915796786214, 1241022397932860673, 2904092311),
  (`RhoFloor.Track116.histogram_collision, 12130670379723433532, 13848642909036751321, 990493304),
  (`RhoFloor.Track116.fresh_record, 6907307725800852447, 10537678196467892180, 3734117768),
  (`RhoFloor.Track116.memo_weight, 5995327747158833880, 7416829219791382692, 3143237595),
  (`RhoFloor.Track116.revisit, 797760268064238211, 9226683097707931180, 2621835238),
  (`RhoFloor.Track116.search_clock, 17315301136763900857, 15947866699953083614, 1585584662),
  (`RhoFloor.Track116.retained_sum, 14377595202276662800, 8965573925074843275, 2724394567),
  (`RhoFloor.Track116.retained_partition, 5758237714010860385, 721631192561849127, 281146209),
  (`RhoFloor.Track116.zero_floor, 13986713067233581341, 8168600402034529361, 2563047206),
  (`RhoFloor.Track116.relative_error, 14739035257385541713, 11167985049037578777, 3850298222),
  (`RhoFloor.Track116.ratio_interval, 12306650522793677248, 15849270801956449222, 3394338478),
  (`RhoFloor.Track116.fallback_step, 249809554073482680, 15629163386013431928, 540783869),
  (`RhoFloor.Track116.exp_limit, 12165790194268240997, 10929308627993735299, 4093397609),
  (`RhoFloor.Track116.fallback_bootstrap, 11027132550055587214, 15496164304927941357, 3486758392),
  (`RhoFloor.Track116.fallback_markov, 11464981182068564043, 14074686614808593512, 586126846),
  (`RhoFloor.Track116.modular_cdf, 5460243594352622479, 6318617626278681719, 3235402323),
  (`RhoFloor.Track116.geometric_convolution, 14857208274554380258, 9671700862090276822, 2393810533),
  (`RhoFloor.Track116.tangent_pow, 423989935208852314, 11215082125745427242, 138791097),
  (`RhoFloor.Track116.population_step, 3225436019459343816, 6633088333615306067, 140354418),
  (`RhoFloor.Track116.geometric_population, 15642312770595531403, 14827209080893162708, 2363334507),
  (`RhoFloor.Track116.geometric_decay, 1168018618705265668, 6051268090864996174, 612655942),
  (`RhoFloor.Track116.histogram_size, 14513034241174516326, 1096192857933667867, 4230179316),
  (`RhoFloor.Track116.masks, 7759712845657523894, 16171066177023821410, 3586252606),
  (`RhoFloor.Track116.all_histograms, 1795249177970142711, 17977666723879401771, 808264864),
  (`RhoFloor.Track116.choose_floor, 17784186341479246602, 2911413420989160815, 1859646961),
  (`RhoFloor.Track116.linear_frontier, 10201680765485595, 4724685303325172770, 293112749),
  (`RhoFloor.Track116.power_frontier, 5796330775511626114, 11856027048422372218, 4045572492),
  (`RhoFloor.Track116.many_states, 3428340894616106971, 18058800115993247267, 3511300156),
  (`RhoFloor.Track116.power_states, 5716179591734292506, 1286338019061444421, 540162860),
  (`RhoFloor.Track116.hist_transition, 3225813088899678225, 5532304016945458363, 1932143829),
  (`RhoFloor.Track116.marked_pair, 11895762109769477582, 7302051889382374647, 611729869),
  (`RhoFloor.Track116.exact_schedule, 5189848453670925205, 13355994463070123067, 2319113323),
  (`RhoFloor.Track116.promise_degree, 1120488431262747439, 13260278774651324756, 3436641855),
  (`RhoFloor.Track116.cone_stops, 11986944112615743592, 5552044381223592177, 3139431128),
  (`RhoFloor.Track116.full_record_axes, 5994418738171816675, 5820408206603935003, 4032273990),
  (`RhoFloor.Track116.bank_stabilizer, 3755034658426839555, 13194947702167278545, 3920734439),
  (`RhoFloor.Track116.promise_patch, 4812349381531292304, 1498138296196729841, 2371230188),
  (`RhoFloor.Track116.product_loss, 14461543451880560225, 15487201686688252924, 1530924701),
  (`RhoFloor.Track116.zero_relative, 1212357377795404169, 13798151117320490904, 2879288921),
  (`RhoFloor.Track116.clock_product, 14196489054040353646, 17521880999762936006, 180706737),
  (`RhoFloor.Track116.label_precision, 3732622699628091595, 9984518910360505260, 3138456379),
  (`RhoFloor.Track116.storage_capacity, 4485426510072788429, 13684868691622314939, 536544899),
  (`RhoFloor.Track116.capacity_beats_clocks, 3562617908961713766, 7637258298721387240, 2708616616),
  (`RhoFloor.Track116.fallback_exponential, 863536675665508405, 16141037005166647445, 4200421999),
  (`RhoFloor.Track116.modular_exponential, 11238512905559140603, 13500664178239025445, 3362377339),
  (`RhoFloor.Track116.adaptive_failure, 9790832878606349083, 1083133080363104192, 2978968080),
  (`RhoFloor.Track116.singleton_clock, 650816497810702851, 17235171358065229708, 3193254674),
  (`RhoFloor.Track116.description_clock, 8553303666579540389, 10466762388726452739, 573665297),
  (`RhoFloor.Track116.fresh_next, 10857302121539018214, 6249718011864860033, 1128383425),
  (`RhoFloor.Track116.same_next, 5307052306819961470, 6848662655284119641, 3906791684),
  (`RhoFloor.Track116.closed_values, 11725313795155694243, 13916483188735329028, 3287357570),
  (`RhoFloor.Track116.extend_cylinder, 5441404416726553741, 1605071266340711328, 3282204846),
  (`RhoFloor.Track116.estimate_exact, 15715527958008445249, 14263420419048027692, 3902027723),
  (`RhoFloor.Track116.estimate_from_below, 10967728241808582144, 7519257389551379338, 1746549534),
  (`RhoFloor.Track116.envelope_step, 16531124353204861919, 8016785196709645084, 2607273172),
  (`RhoFloor.Track116.child_convolution, 1869605670770287511, 13261004461153264302, 2101711337),
  (`RhoFloor.Track116.finite_population, 12326569525133149824, 1287502389248805010, 842516145),
  (`RhoFloor.Track116.two_children, 13872570327341617697, 10266536127639421057, 906689151),
  (`RhoFloor.Track116.packet_slack, 2540342896903824445, 12033431428707622561, 902425260),
  (`RhoFloor.Track116.packet_parameters, 7181459235050894848, 6652681544156446511, 3307811812),
  (`RhoFloor.Track116.fixed_slack, 15163971859930536043, 12258910273480615311, 3276928653),
  (`RhoFloor.Track116.Ledger.positive, 7247137112193240694, 9967354237240225451, 4084193071),
  (`RhoFloor.Track116.Ledger.price, 2515749497015734115, 9345061565735505951, 1586526927),
  (`RhoFloor.Track116.Ledger.vertices, 10403846622090787703, 14409463927500407064, 2174226952),
  (`RhoFloor.Track116.Ledger.incidence, 12691944846223270082, 12306242734227981283, 333013135),
  (`RhoFloor.Track116.Ledger.support, 3557700625416427744, 5281781627539824276, 1937832615),
  (`RhoFloor.Track116.Ledger.locations, 11494898046289063672, 3799383335085982851, 2995636773),
  (`RhoFloor.Track116.Ledger.output, 11870793165717193513, 18167110402066163689, 3874372201),
  (`RhoFloor.Track116.Ledger.branch, 17159540528192486561, 80343189791397752, 2296816738),
  (`RhoFloor.Track116.Ledger.closed, 9831161256216973845, 9999716601481024196, 1822414324),
  (`RhoFloor.Track116.Ledger.ordered, 13435731651697294746, 8938798730697013239, 3268538473),
  (`RhoFloor.Track116.instTotalRowBefore, 17155198324477862834, 17500307802363440054, 3753683173),
  (`RhoFloor.Track116.instAntisymmRowBefore, 370049530202008419, 4376915716294301623, 633945960),
  (`RhoFloor.Track116.instIsTransRowBefore, 6300117728184620326, 6341447207896005712, 1236614565)]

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
  if printText then IO.println s!"Closure {seen.size} constants, assumptions {base.qsort Name.lt}"

private def checkProof (printText : Bool) (env : Environment) (source : Std.HashSet Name) : MetaM Unit := do
  let some ci := env.checked.get.constants.find? cap | throwError "Missing master"
  let some body := ci.value? true | throwError "Missing master body"
  unless hash ci.type == 1943210732 && hash body == 2989395171 do throwError "Master changed"
  let doc ← IO.FS.readFile "sketches/frontier_tracks/track116_seam25c_3n_mixed_oracle_percrossing_singleton_and_folded_estimates/TRACK116_BRIEF.md"
  let [_, tail] := doc.splitOn "## Ordered signatures\n\n```text\n" | throwError "Missing signatures"
  let [block, _] := tail.splitOn "\n```" | throwError "Signature terminator"
  let lines := (block.splitOn "\n").toArray
  unless lines.size == pins.size && source.size == pins.size && pins.size == 170 do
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
    if (`RhoFloor.Track116).isPrefixOf (privateToUserName n) && !names.contains n then
      throwError "Outside inventory {n}"
  for (n,ci) in env.checked.get.constants.map₂.toList do
    match ci with
    | .defnInfo _ | .thmInfo _ | .inductInfo _ | .ctorInfo _ | .recInfo _ | .quotInfo _ => pure ()
    | _ => throwError "Unexpected local declaration {n}"
  unless mods.size == 27 && numPrivate == 208 &&
      roots.size == 551 && names.size == 551 && names.contains cap do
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
  let stamp : UInt64 := 10210713825080102818
  let [front, tailText] := source.splitOn ("let stamp " ++ ": UInt64 := ")
    | throwError "Invalid source marker"
  let digest := hash (front ++ (tailText.dropWhile Char.isDigit).toString)
  unless digest == stamp do throwError "Audit source seal {digest}"
