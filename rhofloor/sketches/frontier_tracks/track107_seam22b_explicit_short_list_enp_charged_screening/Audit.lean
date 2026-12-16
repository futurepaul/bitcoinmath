import Lean
import RhoFloor.Frontier.Track107

-- Audit traversal and dual signature checks adapted from Tracks 97, 101, 102 and 105.
-- Ordered direct components. Pins include the rendered length, ordinary text,
-- fully explicit text and the complete constructor representation of the type.
private def typePins : Array (Lean.Name × Nat × UInt64 × UInt64 × UInt64) := #[
  (`RhoFloor.Track107.recorded_mass, 368, 9553526925062862995, 8678176636165467712, 5093489161318183121),
  (`RhoFloor.Track107.closed_lists, 607, 716167120857741293, 6410171272816117094, 11333383995368076356),
  (`RhoFloor.Track107.chunk_events, 972, 14262950298515439338, 1385289216034178570, 1548073403936292487),
  (`RhoFloor.Track107.finite_additive, 2299, 10466958079271703697, 12155264498910281941, 806856815447565109),
  (`RhoFloor.Track107.avoid_rare, 218, 12777389566002387021, 15396386415404920512, 780125230370438774),
  (`RhoFloor.Track107.label_mass, 208, 9776440220077100885, 13567661271727438941, 4256983033977370698),
  (`RhoFloor.Track107.rectangle_bound, 201, 3143487981354448325, 7631312829744357191, 16155830221270669683),
  (`RhoFloor.Track107.boundary_union, 383, 1114814200006670017, 3204009760372013039, 4099587829616235526),
  (`RhoFloor.Track107.fractional_escape, 457, 9168727487490981786, 1175610686267975153, 13326259608024426882),
  (`RhoFloor.Track107.additive_bound, 459, 1121698962283331223, 14944984214783834463, 7380048388495343176),
  (`RhoFloor.Track107.one_block, 266, 14274900522420456236, 7028863055221107433, 10870548165422917315),
  (`RhoFloor.Track107.bottom_counterexample, 539, 1773296963863255948, 4980043133917677130, 416397445648219745),
  (`RhoFloor.Track107.ag_subspace, 185, 15736809927571050304, 11709190680414397579, 4225974799516154992),
  (`RhoFloor.Track107.rm_terms, 154, 1835900325308696662, 1534367361722540347, 10105385323368572032),
  (`RhoFloor.Track107.nw_banks, 355, 11281356163975208628, 10551889435558148127, 15140061846787175770),
  (`RhoFloor.Track107.nw_price, 208, 6090188007900971677, 15054061545196158457, 9871222923765664008),
  (`RhoFloor.Track107.bias_multiplier, 207, 17378060217524092473, 6330641525130462024, 5464070081055842805),
  (`RhoFloor.Track107.bias_kill, 148, 6543629055744142179, 7675619530559907546, 4791172521172457789),
  (`RhoFloor.Track107.shear_inverse, 171, 8599084054325435290, 15295285622671320866, 4886771193914534642),
  (`RhoFloor.Track107.checkpoint_replay, 296, 4568838405676240810, 4064550147815995543, 35377681729453273),
  (`RhoFloor.Track107.walk_storage, 120, 16806677738194176863, 13594338040517907553, 2786935002451178976),
  (`RhoFloor.Track107.walk_limit, 388, 5194174106577350194, 4308344859037587322, 12565822941641211975),
  (`RhoFloor.Track107.walk_example, 141, 8473631920833210466, 10782056939251140057, 10290387571187485990),
  (`RhoFloor.Track107.design_intersection, 208, 12450140032909575158, 18313596827103331361, 393524981195212331),
  (`RhoFloor.Track107.open_record, 275, 16467500485079648204, 8223416543272136263, 14167084851552343456),
  (`RhoFloor.Track107.short_cycles, 298, 14641849475686032756, 9614162600840897321, 7596388795398339160),
  (`RhoFloor.Track107.loop_port_inj, 209, 2253557160955793945, 13231761454992977283, 1083328252649417001),
  (`RhoFloor.Track107.loop_record, 316, 18026097122109034291, 7466381974907923235, 4015079602009441672),
  (`RhoFloor.Track107.few_cycles, 473, 8348452961509778121, 8690908405190987665, 17321887427525887633),
  (`RhoFloor.Track107.two_hash_obstruction, 838, 18436526829666915578, 16022150975022814272, 14000347435935316912),
  (`RhoFloor.Track107.port_injective, 148, 3365533555389938702, 302053556332191672, 14592145345990350044),
  (`RhoFloor.Track107.cycle_extract, 182, 2728271351621627359, 12313735704112391672, 2006288833464876705),
  (`RhoFloor.Track107.weighted_masks, 137, 6953165231715727514, 13987453852989944478, 13337095830334337697),
  (`RhoFloor.Track107.mask_bound, 140, 886282528455907302, 8056314137473789933, 611535988621027178),
  (`RhoFloor.Track107.half_margin, 84, 12382873731337590186, 12433426197779857584, 8402670959308029006),
  (`RhoFloor.Track107.joint_fraction, 258, 9763013524308499774, 12001805087326192240, 1575528977942860705),
  (`RhoFloor.Track107.sparse_fraction, 201, 14532378687518522309, 2683563866802399363, 13129120696443339913),
  (`RhoFloor.Track107.rank_at_linear, 278, 12360966405872917642, 8708674905840126248, 9134445724347897078),
  (`RhoFloor.Track107.private_fraction, 286, 3339970097752267132, 4267641022812482987, 4795026810521034962),
  (`RhoFloor.Track107.linear_syndrome, 554, 17698656926717378719, 4251479071883836280, 10072112239905163688),
  (`RhoFloor.Track107.exceptional_cells, 216, 15376154069662000484, 8050289957776450997, 15666626657491498276),
  (`RhoFloor.Track107.delta_cube, 197, 13623790828316315259, 5904544888844466750, 16072653901571948682),
  (`RhoFloor.Track107.multi_cube, 203, 2667705814900188345, 3660582858762456820, 2508718716541338813),
  (`RhoFloor.Track107.simultaneous_toggle, 573, 1265347748773832575, 14859739098472760215, 4147948855949733238),
  (`RhoFloor.Track107.union_exceptions, 178, 10790651969418597033, 1811837230814529499, 12236736186704531431),
  (`RhoFloor.Track107.seal_limit, 188, 13548183466677723575, 18443942996196681649, 14753195672036535368),
  (`RhoFloor.Track107.extension_example, 239, 578083382312623590, 2602296467401025791, 7593614887278244707),
  (`RhoFloor.Track107.forest_onto, 217, 16633747691736638203, 14035798429036779044, 5085348940930908181),
  (`RhoFloor.Track107.forest_flat, 288, 16402313071564217225, 6363449512434056667, 9341451015051396972),
  (`RhoFloor.Track107.delete_cycles, 394, 7582087607690765227, 12261546614393545145, 7219595222843009220),
  (`RhoFloor.Track107.xor_example, 202, 17368008086962085339, 10643182934271191652, 3212019084753708190),
  (`RhoFloor.Track107.many_pairs, 234, 6131483979051141295, 22631313644029105, 1807201808288510229),
  (`RhoFloor.Track107.moments, 285, 15001788962289509960, 2370161606267993908, 10175953129145031757),
  (`RhoFloor.Track107.good_hash, 548, 11858681145690107177, 8965528824472850487, 1499034088013930863),
  (`RhoFloor.Track107.lookup_flat, 263, 3368144762486895260, 17536901087810056131, 17618442721816399582),
  (`RhoFloor.Track107.fractional_cover, 690, 13011168017568606957, 11607561640425256930, 3768813401055698963),
  (`RhoFloor.Track107.real_fraction_gap, 187, 15245851416373926571, 8546034671957165791, 9017681539799641029),
  (`RhoFloor.Track107.fractional_general, 761, 6150233425338990430, 11201168826439697710, 12086123378828509986),
  (`RhoFloor.Track107.interpolation, 302, 12796329484627624038, 2302085588288795233, 2819937695513794983),
  (`RhoFloor.Track107.polynomial_hash, 455, 16276093138957905975, 14953618064430844929, 14167862902224148133),
  (`RhoFloor.Track107.collision_probability, 551, 5350724183750304588, 1312958524524113609, 2904622053675762109),
  (`RhoFloor.Track107.pack_pairs, 275, 1017814434990808872, 8682077014297367121, 10819371865400062439),
  (`RhoFloor.Track107.ordered_choices, 106, 13791625271632844697, 2261306204831329515, 11571894329935531503),
  (`RhoFloor.Track107.horner, 164, 6313190823942004842, 9653589438170674787, 7138811823189565964),
  (`RhoFloor.Track107.invert_tree, 204, 12073334983707570825, 3657543445777694165, 15165986907120364091),
  (`RhoFloor.Track107.invert_chain, 174, 7336038354060916988, 312350430918807819, 18071738488500901083),
  (`RhoFloor.Track107.reverse_korten, 474, 3920250090146801291, 9993304555862741755, 6878625117461244130),
  (`RhoFloor.Track107.transcript_clock, 172, 3263271335155626290, 558506185936346423, 1172085927159831826),
  (`RhoFloor.Track107.append_build, 201, 6775406605613194418, 11613598002930791781, 17505787245626159058),
  (`RhoFloor.Track107.batch, 249, 2184643771732434276, 10453797529373954798, 13485992931032630401),
  (`RhoFloor.Track107.minterms, 351, 10536993163636243175, 7975469132266584259, 15915425170307420736),
  (`RhoFloor.Track107.mask_bank, 349, 12409685437015375866, 17128717852218936383, 13536875672872569301),
  (`RhoFloor.Track107.row_select, 543, 7646860430996723958, 11145231555517595785, 12074650465996614469),
  (`RhoFloor.Track107.elementary_lookup, 654, 16642617137730918640, 6943042432232791114, 3479944028978848261),
  (`RhoFloor.Track107.exponential_margin, 74, 15185159540540397015, 6343953151240824825, 10866500938198116347),
  (`RhoFloor.Track107.payload_scale, 179, 17330681414478741098, 1245757603357263862, 11785652685354846007),
  (`RhoFloor.Track107.actual_payload, 176, 14784753257239674311, 12073544711277284531, 8478635022102507639),
  (`RhoFloor.Track107.mux_value, 104, 3792912901879803143, 13465226921222649027, 10651203309933006901),
  (`RhoFloor.Track107.mux_cost, 93, 5661551770350453247, 8352660220369845956, 5526200975443983863),
  (`RhoFloor.Track107.mux_width, 165, 1796021749382392798, 15533320856829584408, 1142617920484126644),
  (`RhoFloor.Track107.private_tables, 110, 7227757701827966663, 14860073971950180499, 14570259338809959029),
  (`RhoFloor.Track107.formula_enumeration, 170, 8455588237112254542, 13173029590131121631, 18052856774173325896),
  (`RhoFloor.Track107.formula_distinct, 120, 11773729477975629072, 2057319503144317294, 16215320835515033311),
  (`RhoFloor.Track107.formula_failure, 214, 16233881021070854417, 6376225384456038098, 17819929623280932697),
  (`RhoFloor.Track107.mixed_encoding, 397, 15617920970822373433, 15526740006977266259, 8354816737115400041),
  (`RhoFloor.Track107.force_one, 362, 10420180636241272683, 18381394635797007316, 8298789340054199582),
  (`RhoFloor.Track107.force_adaptive, 614, 5745969498494091849, 47886998245753018, 12734372646422301132),
  (`RhoFloor.Track107.fresh_keys, 203, 13661162948454800820, 12118244335166267331, 15868072875763091004),
  (`RhoFloor.Track107.storage_stage, 376, 5731821644286102447, 6178625895910452992, 11943296957094061083),
  (`RhoFloor.Track107.hidden_message, 244, 653324486517021626, 2708560505865382868, 14098236407938780319),
  (`RhoFloor.Track107.parallel_separation, 496, 5489077520184326028, 6402005671220153506, 12142585206184556279),
  (`RhoFloor.Track107.fixed_constant, 143, 17971241755578151078, 12691043273108047397, 5598073148383112412),
  (`RhoFloor.Track107.path_split, 351, 10411542149233954312, 17977421015934719585, 13180327296379504102),
  (`RhoFloor.Track107.path_escape, 204, 8573243869976076347, 11229929319347792490, 15640875392737401413),
  (`RhoFloor.Track107.reuse_escape, 909, 16343817194103262070, 10215236722229186525, 6806613998219809142),
  (`RhoFloor.Track107.memory_example, 107, 17149966466796061065, 8438902869137482991, 4885464442157095362),
  (`RhoFloor.Track107.prefix_np, 163, 14469506467039362715, 2054119409764535167, 13813857482673917272),
  (`RhoFloor.Track107.prefix_mono, 127, 6955234235031749969, 1870659963379163955, 7401623084457395191),
  (`RhoFloor.Track107.bisect_spec, 240, 10389937611638277353, 1068892336329010779, 17117512840155179293),
  (`RhoFloor.Track107.sentinel, 246, 4672825596704969332, 5590037898100126812, 2958297885650817441),
  (`RhoFloor.Track107.tape_count, 90, 14546802578450278146, 1666255496179484295, 2320146941084360473),
  (`RhoFloor.Track107.enumerate_answers, 214, 12080435491851750099, 14980563486354275590, 1103655174926586022),
  (`RhoFloor.Track107.transcript_order, 318, 3852537708643228038, 3725531721717260267, 14288422118292098650),
  (`RhoFloor.Track107.first_hole, 218, 10242322174097697370, 11540578082370208157, 14941496818843144750),
  (`RhoFloor.Track107.four_way, 1041, 14045630726657477503, 1925705232661018813, 14228558833270579107),
  (`RhoFloor.Track107.prefix_obstruction, 218, 5190986280288944547, 7685504541162348740, 12565725728544381432),
  (`RhoFloor.Track107.lower_half_certificate, 307, 3249619699734295705, 16292171437611594746, 7779323104915610073),
  (`RhoFloor.Track107.four_way_witness, 265, 4127443340719404559, 5656723008346555880, 6811190614212351971),
  (`RhoFloor.Track107.address_grows, 120, 2317706254949626226, 17024896100665894416, 12077567444870255465),
  (`RhoFloor.Track107.scale_separation, 240, 13303138788763332246, 3031647757619427573, 12550271545025089639),
  (`RhoFloor.Track107.boundary_exists, 254, 8800067884903341129, 13442174034205646568, 1194094541517883379),
  (`RhoFloor.Track107.fractional_width, 411, 233112166186320799, 1239344173588547918, 16004270842051346420),
  (`RhoFloor.Track107.additive_saving, 435, 15314116705128046140, 5147817101374002107, 9108838651129331662),
  (`RhoFloor.Track107.ratio_bound, 271, 11965263205999026277, 8722671780695591824, 15737120054678891736),
  (`RhoFloor.Track107.limited_ratio, 722, 14450636643953773121, 6335375119618196528, 1867396466041648667),
  (`RhoFloor.Track107.ladder, 93, 12015704271335428280, 14846105068720458469, 11590214060769938535),
  (`RhoFloor.Track107.power_room, 135, 7233338896289596197, 10822668938813102664, 13083918074938234727),
  (`RhoFloor.Track107.raw_capacity, 228, 9610048542369081528, 17248571034483683728, 16529937845741799831),
  (`RhoFloor.Track107.raw_field, 114, 11731735011887752711, 585819381408224418, 16893120883197045547),
  (`RhoFloor.Track107.payload_total, 254, 10017312495710142892, 1899705406855175500, 15646070472780136563),
  (`RhoFloor.Track107.retained_gate, 318, 11099425193204394502, 7216983582314584027, 17717694323676022054),
  (`RhoFloor.Track107.raw_witness, 283, 6885097888072307867, 11110176075706623603, 9726029514130594425),
  (`RhoFloor.Track107.parse_unique, 353, 5799582962921794606, 1831321628149777461, 8911328982520932667),
  (`RhoFloor.Track107.fixed_pad, 134, 12939365100702560298, 7925791888494382054, 8085369038417902245),
  (`RhoFloor.Track107.path_count, 518, 7586417965562433544, 9373330916113223281, 9745537484164177523),
  (`RhoFloor.Track107.dp_split, 229, 4253932301286886159, 8294315568814649853, 5572770404136254512),
  (`RhoFloor.Track107.smaller_child, 227, 12627705441483911402, 4717813095820275117, 16809920804272092796),
  (`RhoFloor.Track107.limited_singleton, 405, 8136483774393046090, 8898332209813660538, 5650408372312613964),
  (`RhoFloor.Track107.dp_example, 139, 223461284216487051, 15232329944981771305, 16379193943881943405),
  (`RhoFloor.Track107.exact_scale, 339, 17762111316827068680, 395895739553828504, 12234428326964989156),
  (`RhoFloor.Track107.description_count, 159, 7495279668508070520, 119240441989327573, 13307781443710797182),
  (`RhoFloor.Track107.one_xor, 137, 10647153051483631446, 301245450729749954, 17353019862716075135),
  (`RhoFloor.Track107.dense_bound, 149, 2170927944312029103, 12989116536906615861, 1985093930436568511),
  (`RhoFloor.Track107.subset_ors, 146, 13047279073314592447, 8736847644378939223, 2836997999324327082),
  (`RhoFloor.Track107.lookup_select, 186, 1075944313693918338, 6561183945728790385, 846310122572928765),
  (`RhoFloor.Track107.lookup_ledger, 155, 10156855349515028246, 12208760475571452574, 6701272530971861564),
  (`RhoFloor.Track107.payload_card, 227, 17157621781765379941, 3636944146677492425, 12593052026177437342),
  (`RhoFloor.Track107.test_one, 328, 2912250284596534051, 2895219711688140186, 5166432596576257315),
  (`RhoFloor.Track107.screening_transfer, 819, 15071879118659813207, 6936391381991846298, 1483090658628529357),
  (`RhoFloor.Track107.exponential_screen, 194, 1361891564543993390, 15733834662004352882, 860587220318867655),
  (`RhoFloor.Track107.mask_library, 149, 17116175361072455541, 17618356487180547600, 9288200813026302648),
  (`RhoFloor.Track107.split_groups, 312, 18367710751847850627, 4327984004821118625, 13386630612329447236),
  (`RhoFloor.Track107.floors, 146, 3425771521911684276, 14898934705554614890, 2739549011762568529),
  (`RhoFloor.Track107.ceil_groups, 165, 10987896188183897020, 15972927204582504864, 3066823433369552613),
  (`RhoFloor.Track107.sparse_synthesis, 574, 8796403335274104151, 7260927310963318078, 17700885309642530456),
  (`RhoFloor.Track107.pivot_support, 262, 10851797245573410467, 14376149154187023315, 17826601161772022918),
  (`RhoFloor.Track107.rank_test, 368, 14631980835751750472, 1136606949141038562, 16854118325471664424),
  (`RhoFloor.Track107.missing_syndrome, 222, 5522111597313102752, 14192554096979824698, 11895154588235627835),
  (`RhoFloor.Track107.block_price, 248, 17993230586638296108, 13275923435903108559, 8487943612387878603),
  (`RhoFloor.Track107.algebraic_stage, 764, 1534066412528928299, 235914743440777176, 9485609757102815115),
  (`RhoFloor.Track107.store_and_hide, 1047, 3268155427554128067, 13260193719334824377, 13318436584839560802),
  (`RhoFloor.Track107.hidden_example, 139, 14324547112412056305, 2663382015774332297, 839296669887966170),
  (`RhoFloor.Track107.forcing_example, 234, 6212041366025670226, 14708509666702680812, 9268315023296216798),
  (`RhoFloor.Track107.endpoint_matches, 582, 183567788538224197, 14514650345378076641, 12636972198469351683),
  (`RhoFloor.Track107.trail_union, 328, 13980112445833554933, 5825224352320337145, 14203119313933334074),
  (`RhoFloor.Track107.cycle_geometric, 84, 7966038362583767000, 3640356855651338557, 668658655265778936),
  (`RhoFloor.Track107.cycle_product, 192, 16827748339925254136, 4886130410398859931, 9993366047457614786),
  (`RhoFloor.Track107.trail_and_cycles, 128, 5144424952200481447, 1764263693432849233, 6286951043604017487),
  (`RhoFloor.Track107.common_forest, 811, 3630007409432483690, 3680028514261082184, 15148056673332952179),
  (`RhoFloor.Track107.additive_cover, 529, 112426629463946940, 503575958088486559, 8461121628499430940),
  (`RhoFloor.Track107.packing_union, 396, 4870547031514639487, 13329803437322955071, 10673062401172950248),
  (`RhoFloor.Track107.additive_probability, 367, 14352043617123437443, 16241179999649774361, 2152718777791655097)]

private def signatures (render : Bool) : Lean.MetaM Unit := Lean.withOptions
    (fun opts => ((opts.set `pp.maxSteps 500000).set `pp.deepTerms true).set `pp.explicit false) do
  let brief ← IO.FS.readFile "sketches/frontier_tracks/track107_seam22b_explicit_short_list_enp_charged_screening/BRIEF.md"
  let [_, stdout] := brief.splitOn "### Verbatim stdout\n\n```text\n"
    | throwError "Missing signature block"
  let [recorded, _] := stdout.splitOn "\n```"
    | throwError "Missing end of signature record"
  let info ← Lean.getConstInfo `RhoFloor.Track107.track107_master_capstone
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
  unless count == 162 && count == typePins.size && remaining.isEmpty do throwError "Incomplete signature comparison"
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

private def cap := `RhoFloor.Track107.track107_master_capstone
private def umbrella := `RhoFloor.Frontier.Track107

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
  (`RhoFloor.Frontier.Track107, #[1,0,1,1,0,1,0]),
  (`RhoFloor.Frontier.Track107Additive, #[8,0,8,4,0,4,0]),
  (`RhoFloor.Frontier.Track107Boundaries, #[10,3,13,8,0,8,3]),
  (`RhoFloor.Frontier.Track107Candidates, #[18,2,20,12,0,14,2]),
  (`RhoFloor.Frontier.Track107Catalog, #[16,7,23,6,0,9,7]),
  (`RhoFloor.Frontier.Track107Cycles, #[8,24,32,2,0,4,24]),
  (`RhoFloor.Frontier.Track107Density, #[8,17,25,8,0,8,17]),
  (`RhoFloor.Frontier.Track107Extension, #[12,3,15,7,0,9,3]),
  (`RhoFloor.Frontier.Track107Forest, #[9,5,14,4,0,6,5]),
  (`RhoFloor.Frontier.Track107Fractional, #[10,9,19,7,0,8,9]),
  (`RhoFloor.Frontier.Track107Hash, #[9,8,17,6,0,8,8]),
  (`RhoFloor.Frontier.Track107Inversion, #[8,0,8,4,0,5,0]),
  (`RhoFloor.Frontier.Track107Lookup, #[16,13,29,9,0,11,13]),
  (`RhoFloor.Frontier.Track107Mux, #[12,11,23,7,0,9,11]),
  (`RhoFloor.Frontier.Track107Oracle, #[15,7,22,8,0,11,7]),
  (`RhoFloor.Frontier.Track107Paths, #[6,6,12,4,0,5,6]),
  (`RhoFloor.Frontier.Track107Queries, #[19,12,31,12,0,12,12]),
  (`RhoFloor.Frontier.Track107Regimes, #[10,10,20,9,0,9,10]),
  (`RhoFloor.Frontier.Track107Reuse, #[18,9,27,12,0,13,9]),
  (`RhoFloor.Frontier.Track107Scale, #[20,11,31,11,0,12,11]),
  (`RhoFloor.Frontier.Track107Sparse, #[13,12,25,9,0,11,12]),
  (`RhoFloor.Frontier.Track107Stages, #[5,1,6,4,0,4,1]),
  (`RhoFloor.Frontier.Track107Trails, #[9,3,12,9,0,9,3])]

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
      if let .opaqueInfo _ := ci then throwError "Opaque declaration {n}"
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
  unless roots.size == 433 && distinctNames.size == 433 do throwError "Kernel inventory changed"
  unless capSeen && expected.size == 162 do throwError "Unexpected component count"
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
    if entry.fileName.startsWith "Track107" && entry.fileName.endsWith ".lean" then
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
  let stamp : UInt64 := 752639508234146367
  let [preamble, rest] := source.splitOn ("let stamp " ++ ": UInt64 := ")
    | throwError "Bad integrity marker"
  let canonical := preamble ++ (rest.dropWhile Char.isDigit).toString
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
  let entries := env.checked.get.constants.map₂.toList
  for (n, ci) in entries do
    if let .opaqueInfo _ := ci then throwError "Opaque local declaration {n}"
  unless hash canonical == stamp do throwError "Audit text changed {hash canonical}"
  let locals := entries.map Prod.fst
  usedDefinitions env (Std.HashSet.ofList locals) `main
  let mods ← moduleList
  let _ ← (audit mods).toIO { fileName := "Audit.lean", fileMap := default } { env := env }
