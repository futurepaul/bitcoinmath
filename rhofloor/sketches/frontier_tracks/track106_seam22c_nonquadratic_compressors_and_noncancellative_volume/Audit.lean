import Lean
import RhoFloor.Frontier.Track106

-- Audit traversal and dual signature checks adapted from Tracks 97, 101 and 102.
-- Ordered direct components. Pins include the rendered length, ordinary text,
-- fully explicit text and the complete constructor representation of the type.
private def typePins : Array (Lean.Name × Nat × UInt64 × UInt64 × UInt64) := #[
  (`RhoFloor.Track106.unambiguous_positive, 274, 18031939036564838850, 14874653961844374177, 8464755556107229178),
  (`RhoFloor.Track106.positive_few, 916, 6857892387082523024, 15641007548525527418, 2734906843170236188),
  (`RhoFloor.Track106.sat_transfer, 342, 1991878400760408511, 6015438211299705888, 11939268741519963195),
  (`RhoFloor.Track106.surviving_pair, 114, 11590135190537916934, 7271771503116452846, 15344566109999040349),
  (`RhoFloor.Track106.small_row, 251, 17051412314374599757, 2144563027694683858, 4788635601406180777),
  (`RhoFloor.Track106.petal_hit, 235, 442049856259871084, 10892915911877022550, 4366705085407830186),
  (`RhoFloor.Track106.conditional_petals, 169, 8412071836128430125, 11021310231943873615, 1646309132685371539),
  (`RhoFloor.Track106.large_row, 223, 3786566592812681400, 14114616852840912495, 8384461069557579976),
  (`RhoFloor.Track106.restricted_rows, 159, 4103894138320658770, 2223078427689461752, 8519728259715567686),
  (`RhoFloor.Track106.advice_elimination, 301, 7765516593100909202, 14401680535993414993, 17337410864454806389),
  (`RhoFloor.Track106.diagonal, 252, 1424188697479128247, 4105276041636424278, 11275694127579300114),
  (`RhoFloor.Track106.strict_sandwich, 229, 10790817882065268657, 4954930464623327397, 10600379291748939638),
  (`RhoFloor.Track106.finite_models, 300, 16966111512318259402, 2437528556947323809, 5152949089712839784),
  (`RhoFloor.Track106.transcript_loss, 278, 16136869484832018962, 12518664283714006623, 10516726449774681967),
  (`RhoFloor.Track106.cross_row_loss, 161, 1001811827635977142, 15794433013246485811, 3016473393092186355),
  (`RhoFloor.Track106.block_defeat, 363, 16214251617410884357, 15205381683038069555, 17269167780264247159),
  (`RhoFloor.Track106.single_oracle, 628, 8234285963119884783, 13965052704455130592, 14455500026934693529),
  (`RhoFloor.Track106.independent_rows, 514, 12956817489436311490, 13368135870440990806, 10117649149171928498),
  (`RhoFloor.Track106.expose_power, 184, 12390344271401629525, 8394034845115326085, 14243244441443762084),
  (`RhoFloor.Track106.moment_iteration, 162, 17144328389958071447, 2437761196716539485, 13031796605862201167),
  (`RhoFloor.Track106.moment_regimes, 235, 1944610502895822894, 1616284077889675916, 8245412943426353055),
  (`RhoFloor.Track106.fourth_moment, 139, 14246672057105394928, 7781630060296533585, 14528412211515873013),
  (`RhoFloor.Track106.sign_step, 163, 8534137946278613211, 4117286096096513700, 9139163761701734605),
  (`RhoFloor.Track106.four_lipschitz, 86, 11222491231391180660, 15791268384935913659, 4059631537220562550),
  (`RhoFloor.Track106.fair_increment, 163, 5648894481693022647, 15736104118068092330, 4708669533199748221),
  (`RhoFloor.Track106.martingale_product, 171, 15638939346576169962, 11355266231820285574, 6189881438857587491),
  (`RhoFloor.Track106.optimized_tail, 145, 8874937733352454245, 14947859264180343083, 1896401008100750517),
  (`RhoFloor.Track106.simultaneous_choice, 341, 3716991486541878017, 3481298610878014128, 1636069274501764031),
  (`RhoFloor.Track106.partition_budget, 181, 5845351033013025304, 18148437991261531440, 283244447780832693),
  (`RhoFloor.Track106.add_rank, 138, 14135559558160367725, 14248850439053879634, 6127712610235685756),
  (`RhoFloor.Track106.rank_union, 283, 4032084210544888156, 4882423839976867908, 860981282341322017),
  (`RhoFloor.Track106.symbolic_cut, 117, 1740317184197432482, 14144234660983122067, 15259763572764693771),
  (`RhoFloor.Track106.forest_quadratic, 313, 6816658752684298893, 10118066467090042055, 15456262684007620291),
  (`RhoFloor.Track106.cubic_witness, 178, 14339594816886420923, 8483253163162876519, 950124599731692161),
  (`RhoFloor.Track106.product_cut, 183, 14670204960044389450, 367174365624209515, 11073777356496261114),
  (`RhoFloor.Track106.detached_charge, 196, 11383451828002895062, 6743211130203600860, 14875657118208704815),
  (`RhoFloor.Track106.restrict_degree, 284, 14679976744503649987, 15361224993181391581, 857949121957599079),
  (`RhoFloor.Track106.raise_bit, 177, 17341537411057587584, 10823810544453222046, 6373736265249081104),
  (`RhoFloor.Track106.substitute_gate, 356, 9089493967030301946, 12553931358938023865, 15070608947648424883),
  (`RhoFloor.Track106.circuit_degree, 185, 9177085732617343602, 13464875595359075512, 14715047905730630888),
  (`RhoFloor.Track106.coordinate_gate, 115, 18073548444766282885, 4792352789094271768, 17513646558012777170),
  (`RhoFloor.Track106.fold_gates, 323, 8578779263914372996, 11245467178135894329, 8014406712806097373),
  (`RhoFloor.Track106.conjunction_gates, 278, 8739766559512812922, 1839818177273528715, 16719355000502796110),
  (`RhoFloor.Track106.product_bank, 467, 8323981465205900268, 15066925181228153595, 20192013669689378),
  (`RhoFloor.Track106.xor_affine, 228, 9923808557204937776, 10421743419049271816, 1254575212089449619),
  (`RhoFloor.Track106.signed_dual, 237, 17641720697520835665, 10626390533701050862, 5054543422327121767),
  (`RhoFloor.Track106.dual_attained, 188, 14239327681230814091, 2843955884328280443, 2609667555058516642),
  (`RhoFloor.Track106.full_ball, 399, 10996720234447682567, 9130192248865409522, 8695285882533191519),
  (`RhoFloor.Track106.pull_power, 249, 1394313530552335065, 7830035720220810712, 12547968798121116082),
  (`RhoFloor.Track106.coordinate_lift, 234, 3889120238416891350, 578223538186463826, 11296008151753109632),
  (`RhoFloor.Track106.gaussian_projection, 381, 1039860642631341098, 18330280239795865299, 17695886663558462689),
  (`RhoFloor.Track106.power_obstruction, 306, 5402742228718304338, 14042761140061753312, 2710149512371870124),
  (`RhoFloor.Track106.whole_girth, 690, 2298581892952628805, 4219311017385302107, 3718450980259278463),
  (`RhoFloor.Track106.repeated_floor, 178, 8518275256093671787, 2182460013395113068, 11263856098618568519),
  (`RhoFloor.Track106.minimizing_p, 143, 4844867224779812541, 16389303172321070573, 4052808066475221034),
  (`RhoFloor.Track106.graph_value, 226, 15474259321446237661, 2091857899556669348, 737971880560485618),
  (`RhoFloor.Track106.balance_pin, 341, 11725644384677140697, 4068258547521893921, 9553994982747618313),
  (`RhoFloor.Track106.graph_gates, 267, 15360902226750143912, 11852447428867911521, 8437176320723400311),
  (`RhoFloor.Track106.balanced_gates, 238, 4714582639893617741, 2122453504983244411, 8393913860487006973),
  (`RhoFloor.Track106.exact_graph, 469, 2586856418144946798, 13858043630051734276, 17372828867204841854),
  (`RhoFloor.Track106.quadratic_parity, 191, 9177266018148619783, 16823831668452636160, 4729263800775972727),
  (`RhoFloor.Track106.exact_balanced, 434, 13628368054344375705, 4435240629151928483, 13188911928168780539),
  (`RhoFloor.Track106.weighted_forest, 326, 17710409378656271567, 10159757242887277060, 11689821492055446367),
  (`RhoFloor.Track106.gap_positive, 86, 15709370562431873208, 16950560791401789626, 9932408238668489736),
  (`RhoFloor.Track106.gap_charge, 183, 4848938274445424975, 9137700730869595495, 9222247045321536132),
  (`RhoFloor.Track106.clipped_edge, 255, 8937417954730586733, 6497081396867283734, 14873467346126258766),
  (`RhoFloor.Track106.fractional_column, 475, 16750084297840709219, 14220390617389655723, 3376095387770246334),
  (`RhoFloor.Track106.column_norm, 224, 1112940985634092054, 14160285573012840562, 15666459578504591213),
  (`RhoFloor.Track106.fractional_power, 335, 11648999186927963408, 9049035970098300340, 11906756309735754528),
  (`RhoFloor.Track106.disable_zeros, 138, 17089477770675600625, 9251769508502014458, 8983193660624256000),
  (`RhoFloor.Track106.minimum_point, 148, 11673715693451689576, 11517999956136987898, 12047809820354204670),
  (`RhoFloor.Track106.active_step, 262, 206977930724924340, 14619560824546809879, 3470056379293194717),
  (`RhoFloor.Track106.gram_projection, 310, 1125675922707387032, 1381676936206140621, 12947484763851510747),
  (`RhoFloor.Track106.gram_numerators, 436, 14866826250437711295, 15945033693288144090, 1758937340199677236),
  (`RhoFloor.Track106.polynomial_bits, 114, 3575098649524305853, 5091718360831013072, 15731094698654484552),
  (`RhoFloor.Track106.log_grid, 131, 5656063241061177902, 2210288807460546138, 15407667197802559916),
  (`RhoFloor.Track106.rounded_total, 368, 8222437723317817793, 10038632873080230667, 13055096622894228310),
  (`RhoFloor.Track106.rounding_witness, 520, 13983242371791443068, 17792199818797343118, 8693726382661689318),
  (`RhoFloor.Track106.dyadic_round, 135, 3444048821670772344, 15949457467107643854, 7143505928985510278),
  (`RhoFloor.Track106.path_rounding, 442, 9653629988509201585, 914628212330941325, 3835355693166568641),
  (`RhoFloor.Track106.six_sockets, 176, 12766574378360358266, 1431442016277584053, 9385540254673472014),
  (`RhoFloor.Track106.socket_count, 164, 570148829371054184, 6404547312922552399, 18365958609889235797),
  (`RhoFloor.Track106.socket_union, 135, 14702574256328857437, 18395145396115984472, 4376239177109573503),
  (`RhoFloor.Track106.transpose_unique, 211, 12530061989735363682, 528024247305370773, 15377292908934241191),
  (`RhoFloor.Track106.character_collision, 235, 12225136567643777262, 8263703393868981084, 14356055298007898993),
  (`RhoFloor.Track106.isolate_rate, 118, 11269561379241151432, 18282958488676313466, 14655329494816523744),
  (`RhoFloor.Track106.list_exponents, 146, 17647067280459841618, 3880235198702695581, 9240695757501540955),
  (`RhoFloor.Track106.trial_list, 363, 16649983872308131465, 8557882427216104802, 5643164239972480185),
  (`RhoFloor.Track106.no_cancellation, 299, 15904273228967312820, 15059769790713312157, 14688848930570027937),
  (`RhoFloor.Track106.fingerprint, 313, 31447344918222980, 13170477136771910599, 9768496213056305114),
  (`RhoFloor.Track106.functional_parity, 162, 4020161371275300245, 1764807266644261902, 10681480276269340487),
  (`RhoFloor.Track106.discrete_product, 144, 4686680426686674777, 16326904255394573427, 1421724627806164715),
  (`RhoFloor.Track106.signed_or, 210, 3590556853475386786, 76122289199840326, 14784038372005554882),
  (`RhoFloor.Track106.pinned_witness, 179, 4654676200557185611, 6328584326506543353, 14873753824074343457),
  (`RhoFloor.Track106.short_volumes, 267, 12244892866853345984, 10328377880431426914, 5477892449318859912),
  (`RhoFloor.Track106.mixed_fiber, 260, 13624348896987312654, 5247816850531033190, 5166686217662739269),
  (`RhoFloor.Track106.geometric_bill, 146, 16841216848288884871, 11904788262219275887, 4727050141788252850),
  (`RhoFloor.Track106.swap_cost, 116, 15193292353823545989, 17758118096393995610, 12175438516825983234),
  (`RhoFloor.Track106.rank_premium, 107, 18188475468754209253, 962653232260451030, 7716076639033403325),
  (`RhoFloor.Track106.occurrence, 205, 3531624959037098857, 14713618153175590856, 13282454565650303897),
  (`RhoFloor.Track106.list_charge, 147, 3453177612638816248, 15166710932815743326, 6538390546905755177),
  (`RhoFloor.Track106.sparse_layer, 144, 1435667289098101175, 8069061345052209382, 17670943906363950242),
  (`RhoFloor.Track106.staircase, 154, 16958945079430002692, 6258065721085866553, 7405977893551605420),
  (`RhoFloor.Track106.sparse_floor, 173, 2302049361802210040, 7335292027352289484, 11760772268210994726),
  (`RhoFloor.Track106.occurrence_floor, 301, 2082587134665074343, 12770903026957925833, 16799881617584777888),
  (`RhoFloor.Track106.shared_frontier, 192, 4649868969755368838, 255087636087910070, 2263667879737355283),
  (`RhoFloor.Track106.mixed_aspects, 181, 512430163851843127, 2016735376702656191, 4602938021494903220),
  (`RhoFloor.Track106.window_transfer, 344, 9726669789763326211, 4738076655007059619, 15906252142707811730),
  (`RhoFloor.Track106.avg_split, 253, 15946616091760758222, 8816948072243976586, 11902255268785135557),
  (`RhoFloor.Track106.sign_gap, 262, 12009451938122945872, 8688577493901021291, 5007754516937641850),
  (`RhoFloor.Track106.sign_mgf, 242, 2894238828982075291, 671136169110405197, 8480994801902881922),
  (`RhoFloor.Track106.orientation_tail, 303, 4249103280453329741, 1048742186459215108, 2643764829011741324),
  (`RhoFloor.Track106.simultaneous_flattening, 380, 16024957072138571491, 8565228774640415820, 7676678458930471906),
  (`RhoFloor.Track106.sign_moments, 213, 7731246361009489906, 7979804046060823276, 9081150467612928882),
  (`RhoFloor.Track106.sign_absolute, 131, 16302149739201266316, 17327816923426867200, 14266034267594616521),
  (`RhoFloor.Track106.cubic_tail, 172, 5154577948047676147, 15791614294636594256, 12420179759451219779),
  (`RhoFloor.Track106.gaussian_positive, 117, 9966321171091887445, 14330569109838947502, 13018144774594047255),
  (`RhoFloor.Track106.gaussian_lift, 487, 8055407898681904151, 14014384593776460761, 9036476300300812156),
  (`RhoFloor.Track106.slot_identity, 213, 260086260420053350, 18071012275234581411, 4044692635781907613),
  (`RhoFloor.Track106.weighted_slots, 461, 4514689833886713953, 8961160838802185747, 7427970264994363702),
  (`RhoFloor.Track106.regimes, 106, 7078640719464904092, 9110495058772510848, 3348189052006053606),
  (`RhoFloor.Track106.gram_denominator, 223, 9244668920465953835, 8626038883673713802, 9029442589212050017),
  (`RhoFloor.Track106.rational_projection, 553, 16593771866368864584, 14440647871285335180, 2411971036641148657),
  (`RhoFloor.Track106.gram_entries, 182, 7836158124601778763, 921522220792365120, 6106886562656751478),
  (`RhoFloor.Track106.grid_compression, 577, 15664790221536754885, 14353128282013439413, 13543908032596741716),
  (`RhoFloor.Track106.constant_pullback, 249, 10947249223689177347, 1128578535099093639, 15430404475229385646),
  (`RhoFloor.Track106.split_equality, 94, 7164176411772196035, 7723158736532796284, 11623841099713576407),
  (`RhoFloor.Track106.column_product, 267, 246588393339248357, 8367259699614322337, 7099436562390254532),
  (`RhoFloor.Track106.support_product, 256, 14768941086732743647, 16489361516596384299, 7584783038163943122),
  (`RhoFloor.Track106.threshold_cap, 161, 12606086215332896518, 3432628530384035457, 14823188703746035790),
  (`RhoFloor.Track106.threshold_retains, 183, 6039282701605037151, 5140310296680454498, 11954449479939700262),
  (`RhoFloor.Track106.entropy_tail, 217, 18318358443944526516, 11505569563342485174, 12017058598965003218),
  (`RhoFloor.Track106.half_threshold, 166, 4443618941012794456, 14839483389708179740, 14119839996508504281),
  (`RhoFloor.Track106.split_witness, 360, 2745894185314780277, 14147916272262600479, 16662686421440704651),
  (`RhoFloor.Track106.group_variance, 194, 4253671657075827896, 18025210405824079653, 11399220063684250547),
  (`RhoFloor.Track106.sharp_factor, 172, 12634917249428289058, 1113185917846154443, 7246981283745746110),
  (`RhoFloor.Track106.independent_input, 260, 5874782800564811319, 7457967909113228081, 18061881628329754379),
  (`RhoFloor.Track106.dependent_update, 240, 3470617650632311677, 12000398134199844943, 18298601253167557990),
  (`RhoFloor.Track106.emit_row, 260, 2977187381377444802, 3913476448527306225, 11179807147206411431),
  (`RhoFloor.Track106.delete_row, 392, 17691504320856377762, 11505961728327024303, 8439322404394055254),
  (`RhoFloor.Track106.stream_cost, 204, 1233044758172583111, 9572572912500434447, 15522217083827945734),
  (`RhoFloor.Track106.common_window, 446, 5627931468481719491, 12837609917781023851, 8483782368165719822),
  (`RhoFloor.Track106.tuple_count, 181, 8838693523168635182, 14109236277043857252, 11199141406964315013),
  (`RhoFloor.Track106.factorial_moment, 415, 3155138450465437938, 13102913034779277615, 8529265578257459516),
  (`RhoFloor.Track106.markov, 282, 3760324443966672008, 1103396584717323437, 2786671671320847565),
  (`RhoFloor.Track106.upper_tail, 387, 4152724359357621905, 5092502192668168146, 16624790613883875606),
  (`RhoFloor.Track106.missing_tail, 234, 8188342164158480436, 10610276545563010714, 5257116893058016203),
  (`RhoFloor.Track106.repetition_budget, 159, 17206996824038577399, 1418176821964498957, 17638869831244809255),
  (`RhoFloor.Track106.choose_advice, 522, 4394627124723206552, 1242436310695966604, 3163263422147519744),
  (`RhoFloor.Track106.wrong_advice, 112, 15382284147928021149, 8243902049319805689, 14878173137071338478),
  (`RhoFloor.Track106.exponential_survivors, 136, 1002467469349163942, 17395732208789538951, 8103033568395597705),
  (`RhoFloor.Track106.repeated_trials, 434, 14017504419551567288, 15898632173501335390, 13166590448644678985),
  (`RhoFloor.Track106.zero_hash_field, 195, 7951375864149529082, 15269808962079023447, 11103509992974080250),
  (`RhoFloor.Track106.pair_variance, 520, 10470360591512219895, 9798074911895102075, 16881681102031772906),
  (`RhoFloor.Track106.parity_uniform, 371, 13345770746271847673, 14198858752792292939, 8778279665345409575),
  (`RhoFloor.Track106.signed_uniform, 353, 8472030232001573297, 3418361097998877619, 9423623601576986920),
  (`RhoFloor.Track106.rational_uniform, 433, 1769528673747395287, 585957990874557334, 18044587518124426956),
  (`RhoFloor.Track106.denominator_product, 176, 8030821622048701428, 5964093604933592828, 8014837315600033718),
  (`RhoFloor.Track106.alphabet_specialization, 348, 11450312522898213051, 13851534934589725891, 2595843639061082758),
  (`RhoFloor.Track106.reciprocal_obstruction, 85, 6807749386489256445, 7846064705041308139, 7364511574157361325),
  (`RhoFloor.Track106.primitive_one, 136, 1031866408064074236, 12808374694724186590, 12359053378051616746),
  (`RhoFloor.Track106.matrix_specialization, 409, 1987406429446294217, 9153651729569227621, 612939867583073643)]

-- The fresh runtime environment lacks printer extensions. Both passes check the
-- pairing above. During elaboration also reproduce the exact text with notation.
private def signatures (render : Bool) : Lean.MetaM Unit := Lean.withOptions
    (fun opts => ((opts.set `pp.maxSteps 500000).set `pp.deepTerms true).set `pp.explicit false) do
  let brief ← IO.FS.readFile "sketches/frontier_tracks/track106_seam22c_nonquadratic_compressors_and_noncancellative_volume/BRIEF.md"
  let [_, stdout] := brief.splitOn "### Verbatim stdout\n\n```text\n"
    | throwError "Missing signature block"
  let [recorded, _] := stdout.splitOn "\n```"
    | throwError "Missing end of signature record"
  let info ← Lean.getConstInfo `RhoFloor.Track106.track106_master_capstone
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

private def cap := `RhoFloor.Track106.track106_master_capstone
private def umbrella := `RhoFloor.Frontier.Track106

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
  (`RhoFloor.Frontier.Track106, #[1,0,1,1,0,1,0]),
  (`RhoFloor.Frontier.Track106Advice, #[24,3,27,18,0,18,3]),
  (`RhoFloor.Frontier.Track106Cuts, #[20,14,34,18,0,19,14]),
  (`RhoFloor.Frontier.Track106Degree, #[10,0,10,9,0,9,0]),
  (`RhoFloor.Frontier.Track106Dual, #[11,15,26,10,0,11,15]),
  (`RhoFloor.Frontier.Track106Embedding, #[12,7,19,7,0,9,7]),
  (`RhoFloor.Frontier.Track106Fractional, #[9,11,20,7,0,8,11]),
  (`RhoFloor.Frontier.Track106Gram, #[11,4,15,11,0,11,4]),
  (`RhoFloor.Frontier.Track106Isolation, #[18,6,24,15,0,17,6]),
  (`RhoFloor.Frontier.Track106Matrix, #[13,7,20,13,0,13,7]),
  (`RhoFloor.Frontier.Track106Orientation, #[18,9,27,8,0,13,9]),
  (`RhoFloor.Frontier.Track106Projection, #[5,10,15,5,0,5,10]),
  (`RhoFloor.Frontier.Track106Range, #[6,0,6,4,0,5,0]),
  (`RhoFloor.Frontier.Track106Split, #[13,12,25,11,0,12,12]),
  (`RhoFloor.Frontier.Track106Stream, #[6,1,7,6,0,6,1]),
  (`RhoFloor.Frontier.Track106Tickets, #[12,3,15,12,0,12,3]),
  (`RhoFloor.Frontier.Track106Uniform, #[11,8,19,8,0,8,8])]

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
      if let .opaqueInfo _ := ci then throwError "Opaque component {n}"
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
  unless roots.size == 310 && distinctNames.size == 310 do throwError "Kernel inventory changed"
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
    if entry.fileName.startsWith "Track106" && entry.fileName.endsWith ".lean" then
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
  let declarations := env.checked.get.constants.map₂.toList
  for (n, ci) in declarations do
    if let .opaqueInfo _ := ci then throwError "Opaque audit declaration {n}"
  let locals := declarations.map Prod.fst
  usedDefinitions env (Std.HashSet.ofList locals) `main
  let mods ← moduleList
  let _ ← (audit mods).toIO { fileName := "Audit.lean", fileMap := default } { env := env }
