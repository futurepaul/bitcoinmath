import Lean
import RhoFloor.Frontier.Track114

-- Dependency traversal and final parser check adapted from Track 111.
open Lean Meta Elab Command

run_cmd do
  if (← getFileMap).source.contains ("#ex" ++ "it") then
    throwError "Unexpected early exit"

private def umbrella := `RhoFloor.Frontier.Track114
private def cap := `RhoFloor.Track114.track114_master_capstone

private def inventory : Array (Name × Nat × Nat × UInt64) := #[
  (`RhoFloor.Frontier.Track114, 1, 0, 3964475964500049236),
  (`RhoFloor.Frontier.Track114Assembly, 25, 10, 7455763774683273865),
  (`RhoFloor.Frontier.Track114Barrier, 19, 8, 4231832129980235623),
  (`RhoFloor.Frontier.Track114Base, 5, 1, 8519144459320861108),
  (`RhoFloor.Frontier.Track114Clock, 27, 6, 17305936844057342488),
  (`RhoFloor.Frontier.Track114Codes, 19, 4, 1309722398723789230),
  (`RhoFloor.Frontier.Track114Cyclic, 12, 2, 17677399748861458768),
  (`RhoFloor.Frontier.Track114Filtration, 30, 7, 11683603902591846780),
  (`RhoFloor.Frontier.Track114Forest, 35, 11, 10234017297041040509),
  (`RhoFloor.Frontier.Track114Geometry, 15, 7, 5429290971094870665),
  (`RhoFloor.Frontier.Track114Guess, 13, 1, 16022462186608136822),
  (`RhoFloor.Frontier.Track114History, 12, 5, 6851099686983121474),
  (`RhoFloor.Frontier.Track114Holder, 12, 3, 6181387931161476971),
  (`RhoFloor.Frontier.Track114Images, 16, 7, 1554086911667643155),
  (`RhoFloor.Frontier.Track114Lower, 47, 9, 6954691343944628267),
  (`RhoFloor.Frontier.Track114Masks, 17, 13, 11545932368702583936),
  (`RhoFloor.Frontier.Track114Pair, 9, 2, 9357205613855014937),
  (`RhoFloor.Frontier.Track114Pins, 17, 1, 2715708869434819258),
  (`RhoFloor.Frontier.Track114Potential, 71, 1, 5463970440016339089),
  (`RhoFloor.Frontier.Track114Prefix, 11, 6, 18266575508911109781),
  (`RhoFloor.Frontier.Track114Reduction, 7, 2, 11041954615635141721),
  (`RhoFloor.Frontier.Track114Retune, 6, 2, 26935184831782612),
  (`RhoFloor.Frontier.Track114Return, 36, 20, 526263657122837136),
  (`RhoFloor.Frontier.Track114Reverse, 14, 4, 1188617183592561489),
  (`RhoFloor.Frontier.Track114Root, 26, 4, 640444833285128259),
  (`RhoFloor.Frontier.Track114Routing, 16, 3, 6728811470249450229),
  (`RhoFloor.Frontier.Track114Scan, 5, 1, 1242176090943991014),
  (`RhoFloor.Frontier.Track114Sharp, 11, 4, 18270077254082981765),
  (`RhoFloor.Frontier.Track114Splice, 14, 4, 3678394165780007847),
  (`RhoFloor.Frontier.Track114Splits, 14, 3, 1642654466129363629),
  (`RhoFloor.Frontier.Track114Streams, 24, 0, 5709917286201512779),
  (`RhoFloor.Frontier.Track114Subflat, 12, 6, 9620765908393749630),
  (`RhoFloor.Frontier.Track114Tags, 12, 7, 1048049805955160712),
  (`RhoFloor.Frontier.Track114Trace, 10, 4, 12200049370765238637),
  (`RhoFloor.Frontier.Track114Transfer, 7, 0, 7140437029099673831),
  (`RhoFloor.Frontier.Track114Transform, 9, 4, 5941115217586495812),
  (`RhoFloor.Frontier.Track114Walsh, 17, 7, 11220687457979379509),
  (`RhoFloor.Frontier.Track114Weights, 20, 2, 4076181109396650555),
  (`RhoFloor.Frontier.Track114Witnesses, 12, 4, 17774066462130260448)]

-- Name, rendered signature, full kernel type representation and proof hash.
private def pins : Array (Name × UInt64 × UInt64 × UInt64) := #[
  (`RhoFloor.Track114.pascal_sum, 11824926935009820052, 14681947728994487967, 2491184851),
  (`RhoFloor.Track114.checkpoint_sum, 17354733234355946608, 14890568948039383067, 3441160339),
  (`RhoFloor.Track114.sharp_history_clock, 2937228653208673944, 2673826873921994211, 100807305),
  (`RhoFloor.Track114.quarter_rate, 15202560267944193397, 3354491783789211424, 2238610764),
  (`RhoFloor.Track114.packed_rank, 14400518219559971650, 10247099561034090840, 2207535368),
  (`RhoFloor.Track114.binary_projection, 17315167184269971352, 10444318642838242203, 2142536370),
  (`RhoFloor.Track114.prefix_asymptotic, 11703298673686171360, 16757903982773066065, 3826814944),
  (`RhoFloor.Track114.inverse_pair, 9823423062193729685, 16140119680372863424, 3910514565),
  (`RhoFloor.Track114.plane_criterion, 17153239437429795487, 14207798813365699211, 3652057141),
  (`RhoFloor.Track114.rank_deficit, 8567374309929481664, 7080388585467652824, 669741525),
  (`RhoFloor.Track114.collision_pin, 3292439762343862003, 17406737864369158185, 1833424746),
  (`RhoFloor.Track114.cubic_kernel, 13061585950364383204, 6629975028748004518, 2670525466),
  (`RhoFloor.Track114.six_bases, 10114712965253717912, 5714095522240120889, 3175315979),
  (`RhoFloor.Track114.wedge_count, 4764828269716505056, 578169069371566669, 3913871847),
  (`RhoFloor.Track114.restore_bit, 994695048080192456, 10647206112256947492, 1785056137),
  (`RhoFloor.Track114.projection_loss, 5731576081147200398, 4575094393397646899, 2907484863),
  (`RhoFloor.Track114.bit_cancel, 18402167840043831322, 10225426689790318392, 4293105946),
  (`RhoFloor.Track114.bit_square, 13932859761498482053, 8191197174626662925, 2116459165),
  (`RhoFloor.Track114.sum_bits, 10039602715923792148, 10618892222869875497, 1935423821),
  (`RhoFloor.Track114.cross_term, 14827858783947346592, 10005636106364460959, 2954609422),
  (`RhoFloor.Track114.rounding, 12255994482618776855, 14714251507181382078, 1716982913),
  (`RhoFloor.Track114.powers, 7370611244283279010, 13413328158969823270, 2523568760),
  (`RhoFloor.Track114.forced_move, 8804598644168507582, 5785311929969272878, 899018380),
  (`RhoFloor.Track114.split_prices, 6278665827921325510, 3296592698314912695, 2340069885),
  (`RhoFloor.Track114.support_choice, 10640750227059317789, 2785693839823707079, 952466085),
  (`RhoFloor.Track114.interpolate, 954170104759353472, 6843807879597583241, 2574762571),
  (`RhoFloor.Track114.unary_convex, 13321439053410293253, 1885045344484013714, 3143855407),
  (`RhoFloor.Track114.dual_line, 16685380693991330836, 12872576357482574124, 4217930091),
  (`RhoFloor.Track114.dispatch, 8972893392994152604, 10611995294536408777, 3456509636),
  (`RhoFloor.Track114.crossing, 8264998454916581782, 5457382399450994632, 3537258626),
  (`RhoFloor.Track114.tight_dispatch, 16581670272921820457, 1844095768594601426, 3295098842),
  (`RhoFloor.Track114.ball_size, 13961995567443538748, 14444859647491745397, 526511361),
  (`RhoFloor.Track114.packing, 6729600437231776992, 6691913989528765396, 390323148),
  (`RhoFloor.Track114.quarter_ball, 12318186819276755279, 3538227696004836181, 2610768381),
  (`RhoFloor.Track114.gilbert_varshamov, 15845456057523220701, 9229231169243644776, 1097324769),
  (`RhoFloor.Track114.unique_squarefree, 3562017925321683595, 17768020414701259998, 2417306510),
  (`RhoFloor.Track114.reed_muller_dimension, 15872567415237849852, 3271010710489998846, 1528354516),
  (`RhoFloor.Track114.empty_system, 5297866741685104183, 12007972398528702773, 1407945098),
  (`RhoFloor.Track114.cyclic_split, 10284866865790728533, 15428137539100261459, 1598173070),
  (`RhoFloor.Track114.plane_exclusion, 7395842047626680152, 16928307492894224391, 95954296),
  (`RhoFloor.Track114.forbidden_walsh, 11909702552852827372, 7987182488385354252, 3937068017),
  (`RhoFloor.Track114.empty_rank, 4332144408654506172, 8513510539131151643, 3276680485),
  (`RhoFloor.Track114.split_drop, 14059171895734336148, 11533179136241395673, 1364388130),
  (`RhoFloor.Track114.cyclic_terminal, 2334382106714608987, 310381443335645686, 3278153564),
  (`RhoFloor.Track114.cyclic_clock, 9812022330069270294, 4390637030703518237, 1765353947),
  (`RhoFloor.Track114.binary_prefix, 15705894443299146000, 5624533877231071740, 222087226),
  (`RhoFloor.Track114.cyclic_tree, 9529146978033729487, 13546285468489910145, 1130836887),
  (`RhoFloor.Track114.ranks, 8406567007500937843, 14466831884725635446, 3355235367),
  (`RhoFloor.Track114.dependent_limit, 13992628605240988294, 17840249351344618149, 331269583),
  (`RhoFloor.Track114.later_unit, 16614755310472724371, 7190271900487259144, 1809922823),
  (`RhoFloor.Track114.condition_uniform, 2449849139514338388, 14022971516063390573, 3638250669),
  (`RhoFloor.Track114.append_uniform, 1445328612445277464, 13759662000866112204, 1013397580),
  (`RhoFloor.Track114.fair_row, 8149775753064943349, 17400430193104453547, 493727806),
  (`RhoFloor.Track114.omit_checks, 8608040672858523247, 3620738721769183235, 3690858324),
  (`RhoFloor.Track114.live_raw, 17705094695742127733, 9424071619420840260, 1835449263),
  (`RhoFloor.Track114.live_sub, 11592659525610147907, 8128907787630512262, 3188944415),
  (`RhoFloor.Track114.both_affine, 2252478110913535118, 3834039695822466742, 1975763523),
  (`RhoFloor.Track114.live_sum, 5727711321466456109, 4631157957689556305, 3293266301),
  (`RhoFloor.Track114.live_product, 817544178853864261, 15020114679232625346, 3813340616),
  (`RhoFloor.Track114.retire, 17880513151350517524, 9185142439196837717, 3426484950),
  (`RhoFloor.Track114.process_product, 15188246567986170814, 3357908186070537567, 4071976232),
  (`RhoFloor.Track114.forest_restriction, 2365115524724044004, 11727660894553526259, 1380661089),
  (`RhoFloor.Track114.avg_surj, 15896681927313860764, 10734688892482383222, 984549950),
  (`RhoFloor.Track114.row_space, 6824348793182758692, 17714904784036993911, 2023397683),
  (`RhoFloor.Track114.asymmetric, 11972564725944192236, 196520387163246870, 3943446533),
  (`RhoFloor.Track114.skew_cost, 9172739165938024941, 17806522179694102098, 216876762),
  (`RhoFloor.Track114.influence_rank, 14191779353544092769, 8130552416978534510, 3368776685),
  (`RhoFloor.Track114.embedding, 2462427494584009698, 12814056138269957241, 1658565687),
  (`RhoFloor.Track114.unique_coefficients, 9307822164774015226, 12099861931890241830, 2013120929),
  (`RhoFloor.Track114.affine_tests, 13226231879299951811, 11429517786461678313, 52947587),
  (`RhoFloor.Track114.guess_phase, 6677306710309124767, 11195832915158340179, 970663777),
  (`RhoFloor.Track114.guess_count, 2310977100722452246, 14567235128201377559, 3001053975),
  (`RhoFloor.Track114.skip_free, 1102094199365657605, 10944694169437241046, 2323790964),
  (`RhoFloor.Track114.formal_fiber, 18107859880465364361, 13689767533822348543, 2649615998),
  (`RhoFloor.Track114.skip_example, 7277817087472540763, 5005063812946227774, 1627737746),
  (`RhoFloor.Track114.history_dimension, 3052003486786528392, 9383640343056627244, 2288044064),
  (`RhoFloor.Track114.substitute_rows, 1380762723360524319, 1260981987683766433, 2973205035),
  (`RhoFloor.Track114.span_representation, 15612590874902166273, 4790303695612212128, 2434845952),
  (`RhoFloor.Track114.later_cancellation, 6802560901124732344, 16491141351467560965, 1656487797),
  (`RhoFloor.Track114.inactive_substitution, 16420110033870604747, 12417537507255940417, 968445177),
  (`RhoFloor.Track114.raw_reduction, 14783996859535284923, 12662171797599984150, 212631905),
  (`RhoFloor.Track114.character_fold, 10987465267116022616, 5242846527652485562, 435451806),
  (`RhoFloor.Track114.interpolate_sums, 10844324860524446063, 1132757017290199012, 3008306188),
  (`RhoFloor.Track114.small_zero_powers, 2681817276100783854, 12176216922159065206, 3065283412),
  (`RhoFloor.Track114.golden_rate, 17290195319229744917, 3738594357419081512, 1239093314),
  (`RhoFloor.Track114.independent_moment, 8082978336500026922, 12305225048012043514, 4024600094),
  (`RhoFloor.Track114.rank_moment, 9100906973545475460, 10047619494868023137, 1609336351),
  (`RhoFloor.Track114.feasible_count, 11688394807330401410, 5362444929338620742, 3493951044),
  (`RhoFloor.Track114.merged_exceptions, 395084320504017125, 4040319416927616675, 931634533),
  (`RhoFloor.Track114.graph_table, 17687182261480660867, 2339619675665298523, 3491609398),
  (`RhoFloor.Track114.all_images, 16868054908402753193, 11702297060709009505, 625336668),
  (`RhoFloor.Track114.line_return, 7780718233813017735, 1370487966214364045, 4138665622),
  (`RhoFloor.Track114.plane_return, 7761346995440540808, 12327246454053851764, 3166612437),
  (`RhoFloor.Track114.fixed_return, 1839118407177217326, 16600563869050517275, 2542324278),
  (`RhoFloor.Track114.read_small, 7778001199431415382, 16837972223404283105, 482189571),
  (`RhoFloor.Track114.linearize, 5885069230730510003, 6499423201707915293, 2599564256),
  (`RhoFloor.Track114.codimension, 6554644615818996633, 2604269084396371370, 3039146886),
  (`RhoFloor.Track114.restricted_bound, 11658103180835784650, 7226622838779917831, 3948499319),
  (`RhoFloor.Track114.log_growth, 4974856273368793862, 13454065552766995229, 1511688527),
  (`RhoFloor.Track114.uniform_forest, 3878874393792253805, 13516099249679664809, 3693125730),
  (`RhoFloor.Track114.trace_fanout_one, 17316639919868155523, 9889301008644679478, 3343881677),
  (`RhoFloor.Track114.adjacent, 10641308376088824617, 6980277697517449233, 3790563920),
  (`RhoFloor.Track114.modal, 5212214231050596859, 16664973722796267235, 1825965178),
  (`RhoFloor.Track114.mask_relaxation, 12772170761088493035, 12563307903852578593, 950136590),
  (`RhoFloor.Track114.delta_gate, 8461820714725930514, 17039901250750423980, 4126155516),
  (`RhoFloor.Track114.active_pin, 2282869091939961795, 14497117426326410907, 3398550495),
  (`RhoFloor.Track114.inactive_pin, 12882148485780048109, 4615343831441108690, 2096409305),
  (`RhoFloor.Track114.checked_trace, 18385549282925161937, 15180223579336053034, 893824421),
  (`RhoFloor.Track114.guessed_characters, 14435025477794889256, 3111437525999455621, 3522208392),
  (`RhoFloor.Track114.shear, 3569451309839954614, 1114770385308676803, 4159616385),
  (`RhoFloor.Track114.orient_raw, 2781598474683135902, 3190581011832785095, 1228707708),
  (`RhoFloor.Track114.anchor, 6395248442900175884, 13477796756949218058, 3737568243),
  (`RhoFloor.Track114.restrict_small, 1034091979013274830, 11193499444528896442, 1649143479),
  (`RhoFloor.Track114.raise_small, 10586095392718526949, 12178770014013831986, 980880889),
  (`RhoFloor.Track114.add_small, 15319375670218667505, 13510323462483698854, 1393355293),
  (`RhoFloor.Track114.mul_small, 13700800968294519078, 7411685896090149577, 107919206),
  (`RhoFloor.Track114.constant_on, 5897246341878299134, 17469925690534352762, 2957429457),
  (`RhoFloor.Track114.affine_part, 1621600346965300529, 11681430270891131524, 3644804953),
  (`RhoFloor.Track114.pin, 17464271156590196304, 4429469678061766168, 2327980166),
  (`RhoFloor.Track114.two_point, 14972568356426122590, 4337609728778177685, 527947760),
  (`RhoFloor.Track114.quadratic_pin, 8673971676744501946, 15154277832267568986, 2791751393),
  (`RhoFloor.Track114.leaf_prices, 13955297485633287825, 9105819350382291081, 2877871927),
  (`RhoFloor.Track114.saving, 62903266741491860, 18024010265203221387, 877898565),
  (`RhoFloor.Track114.probability_mass, 5918858068982736243, 11028652539534124937, 349603227),
  (`RhoFloor.Track114.moment_induction, 1713595262566911942, 95668832962316563, 1176406743),
  (`RhoFloor.Track114.change_law, 13988441436295187619, 14709741416876663517, 129672268),
  (`RhoFloor.Track114.schedule, 13804241790444097232, 15259543711622180577, 2732927269),
  (`RhoFloor.Track114.count_pairs, 17596084005123023302, 1884726483557378603, 3100062466),
  (`RhoFloor.Track114.checkpoint, 4698258708168394372, 7809204140556450076, 3964981343),
  (`RhoFloor.Track114.checkpoint_law, 18254387657941475985, 8223857443371955874, 546956936),
  (`RhoFloor.Track114.translated_sources, 12153935053536229242, 10557859250096535855, 1955102524),
  (`RhoFloor.Track114.conditioned_step, 17506121387399375271, 5675253738022361887, 650681209),
  (`RhoFloor.Track114.nonexceptional, 4232320841397112278, 11284975508882642962, 4029935251),
  (`RhoFloor.Track114.no_quadratic_prefix, 13986216808946134152, 5930802067187681447, 1822596021),
  (`RhoFloor.Track114.cut_size, 17098086580706037324, 103582001242335680, 3170535161),
  (`RhoFloor.Track114.ordered_barrier, 3921533873457358870, 861405459297789812, 3428785374),
  (`RhoFloor.Track114.both_sides, 2409177782779842784, 18241330677605797214, 3123882865),
  (`RhoFloor.Track114.pinned_bijection, 10541632244749521242, 4554000159646051070, 234375060),
  (`RhoFloor.Track114.common_free, 14256310695837285724, 5628117781901187643, 4222087161),
  (`RhoFloor.Track114.high_rank_count, 3979110258308464238, 5147425957563649437, 1174917741),
  (`RhoFloor.Track114.fibonacci_floor, 12893873786860178488, 17665401123046235836, 1675122701),
  (`RhoFloor.Track114.primal_barrier, 3750255789529058083, 17024061484451575822, 591615613),
  (`RhoFloor.Track114.branch_entropy, 813698199186948408, 13295781662074868305, 2584170353),
  (`RhoFloor.Track114.dual_barrier, 14790012552722285092, 9616158796153509224, 540258594),
  (`RhoFloor.Track114.absorb, 15872553404344002233, 10099056834122008067, 3406073185),
  (`RhoFloor.Track114.return_binary, 11738969259085154989, 11220528696733473105, 2761417397),
  (`RhoFloor.Track114.return_unary, 8721250309162467158, 7182370192244712121, 2652078602),
  (`RhoFloor.Track114.restore, 711448059416349413, 10153671324956719601, 3684641446),
  (`RhoFloor.Track114.even_six, 8931394251238847093, 10008402624109243353, 3083020782),
  (`RhoFloor.Track114.five_unary, 10709341167222469331, 4981304624874333010, 2269222656),
  (`RhoFloor.Track114.radical_shift, 13681709617486886955, 3987053629506958444, 964828397),
  (`RhoFloor.Track114.radical_rank, 12458694162380676922, 9553359811999487355, 1110199837),
  (`RhoFloor.Track114.frequency_test, 7530194766711309814, 2117762834798660432, 3101240913),
  (`RhoFloor.Track114.frequency_dimension, 5058848848627579157, 14511324481084728642, 36786607),
  (`RhoFloor.Track114.three_rows, 14116862022227613657, 10121252403634397592, 3446720424),
  (`RhoFloor.Track114.reverse_step, 5450905714729691341, 11696735505659592588, 4163573818),
  (`RhoFloor.Track114.transpose_scan, 9890832847315312997, 395817066798263147, 3563042133),
  (`RhoFloor.Track114.reverse_phase, 11838294229183403628, 1926898968345651313, 4181455086),
  (`RhoFloor.Track114.B_upper, 15311991259137298650, 6240800457805756342, 2353546492),
  (`RhoFloor.Track114.Z_upper, 11218818952893369451, 14499404325951267059, 3149396531),
  (`RhoFloor.Track114.B_lower, 17242538459540498646, 4762942916087025300, 2390631697),
  (`RhoFloor.Track114.Z_lower, 13873547355870909195, 7937373570610267732, 1159198011),
  (`RhoFloor.Track114.strict_slack, 17340121687188490667, 13765717895358605214, 3336579981),
  (`RhoFloor.Track114.root_exists, 11016404026920987577, 11854349144517811358, 1684461617),
  (`RhoFloor.Track114.clause_gap, 334912730719025916, 16476691307637798728, 968090514),
  (`RhoFloor.Track114.route_shift, 2235895650827223533, 6062150390622229222, 3222810172),
  (`RhoFloor.Track114.travel_cons, 12630554323781188534, 4497043221481462405, 2340120524),
  (`RhoFloor.Track114.route_cost, 5866114531683740231, 15761832150018385788, 272275292),
  (`RhoFloor.Track114.routed_clause, 8485085503860891783, 59822592875556336, 1048944868),
  (`RhoFloor.Track114.honest_route, 7880561576462973158, 17600274109093675011, 1446710890),
  (`RhoFloor.Track114.routed_sound, 16511899947820090635, 17073526872884493522, 1865235001),
  (`RhoFloor.Track114.routed_witness, 11734751316564658008, 14581717504680969159, 4118858241),
  (`RhoFloor.Track114.reverse_solution, 11564778609118341384, 8644669586230703664, 2155697739),
  (`RhoFloor.Track114.reverse_masks, 17367522277225589305, 5326756382962880024, 2666704897),
  (`RhoFloor.Track114.tilt_sum, 10119515599920359951, 17170988487675747950, 1609780041),
  (`RhoFloor.Track114.heavy_type, 2308587652920979490, 12529486582608326558, 4155713878),
  (`RhoFloor.Track114.padded_balance, 18137498145436092119, 4558920687248361, 4043616464),
  (`RhoFloor.Track114.sharp_sequence, 14016497471724651540, 13106798256116878106, 38974171),
  (`RhoFloor.Track114.adaptive_splice, 10896649097489789193, 9964155369608487702, 1072713608),
  (`RhoFloor.Track114.transcript_bits, 5436949585004033862, 9043609298684059474, 2601195715),
  (`RhoFloor.Track114.rank_pressure, 1435673864176329682, 12668784158765100042, 1251232637),
  (`RhoFloor.Track114.reference_bit, 11051243053040365228, 8985439908330741749, 2554360338),
  (`RhoFloor.Track114.hierarchy_rank, 13931844871941343547, 17505176817375300947, 2683730056),
  (`RhoFloor.Track114.discount_add, 502746249297973942, 2772278062366468808, 3588893376),
  (`RhoFloor.Track114.rounded_upper, 6804092705265857399, 17332573789126689005, 4025062580),
  (`RhoFloor.Track114.paid, 724278504727110905, 511112778158218345, 1678851275),
  (`RhoFloor.Track114.rank_two_price, 1968792078787461557, 4145823852646658988, 4259956924),
  (`RhoFloor.Track114.rank_three_price, 3247638453957267379, 1372943467113053881, 3594926361),
  (`RhoFloor.Track114.fibonacci_price, 3916242133312306800, 7362007445744850171, 2892714266),
  (`RhoFloor.Track114.paid_tree, 6609783673742793322, 17853081859821751918, 3670915925),
  (`RhoFloor.Track114.small_zero_rate, 13292107651413808243, 8409533909706945334, 4081928085),
  (`RhoFloor.Track114.common_fibers, 753564232298564589, 2133730648083510470, 922797373),
  (`RhoFloor.Track114.rare_patterns, 17721136624803517848, 7049448252022859635, 3238869383),
  (`RhoFloor.Track114.prune_level, 1619938985333694830, 6149327812663372897, 1631968941),
  (`RhoFloor.Track114.two_streams, 2345117356491067089, 5055827896396838637, 1337944030),
  (`RhoFloor.Track114.meeting, 14047509274737280378, 12998605053684514132, 2028788672),
  (`RhoFloor.Track114.direct_bill, 1050949106749373697, 1449008368493758329, 4275063163),
  (`RhoFloor.Track114.degree_raise, 9319958314796165164, 4422203034183794671, 2186932942),
  (`RhoFloor.Track114.degree_map, 1237943639601670745, 11953275895194768368, 1673123872),
  (`RhoFloor.Track114.small_support, 4723006356376528458, 6768782048233296682, 1689175665),
  (`RhoFloor.Track114.warning_direction, 7826877255725269098, 15308313302949479486, 3816699926),
  (`RhoFloor.Track114.constant_subflat, 7239956418435344597, 1054434407267793225, 3197334164),
  (`RhoFloor.Track114.tag_room, 12682964804449190883, 7049527970417422969, 1235040315),
  (`RhoFloor.Track114.fresh_plane, 11127136272085195093, 2408802372136937832, 1242992289),
  (`RhoFloor.Track114.separated_tags, 680838549389180885, 5539419034035674583, 665652305),
  (`RhoFloor.Track114.guard_count, 7969130309880679004, 11710031283123278543, 230348138),
  (`RhoFloor.Track114.cell_exact, 5768512131887578766, 4772632229084276977, 555838078),
  (`RhoFloor.Track114.pair_sum, 17864043267508259381, 5309987469739280534, 402980257),
  (`RhoFloor.Track114.triangular_substitution, 14834826382346204274, 18357722013296446927, 1698515068),
  (`RhoFloor.Track114.one_raw_form, 17870907340894973340, 18349436669694094177, 1797784708),
  (`RhoFloor.Track114.verifier_clock, 84219765106167209, 3058183582750799623, 1100082015),
  (`RhoFloor.Track114.unary_gap, 14081111931157979704, 3261483960809959595, 3989548401),
  (`RhoFloor.Track114.hierarchy_transfer, 4101234875682244231, 8106719116876329628, 3949171410),
  (`RhoFloor.Track114.binary_inverse, 4220710350113455045, 18040707291833105348, 3823855913),
  (`RhoFloor.Track114.unary_inverse, 2122301743503979154, 4076420510357497289, 1072417678),
  (`RhoFloor.Track114.second_pass, 14661762499542451108, 5434920016964987155, 3799609773),
  (`RhoFloor.Track114.cyclic_example, 6554260294321080361, 17867303928466063293, 2131670567),
  (`RhoFloor.Track114.translated_example, 13550064794129949423, 14931866127874356661, 1273535370),
  (`RhoFloor.Track114.gate_expansion, 5137193180697543370, 17086955769967210579, 722275927),
  (`RhoFloor.Track114.affine_expansion, 2957632020606532234, 6212956370466600836, 3064223424),
  (`RhoFloor.Track114.system_walsh, 16548180581720157425, 2571641773432995050, 556827417),
  (`RhoFloor.Track114.joint_rank, 5824278814375611628, 3379508018761554476, 2181666109),
  (`RhoFloor.Track114.fiber_cancellation, 11949565020972245296, 7951624521389951194, 4055223990),
  (`RhoFloor.Track114.scan_weight, 6067115934096542991, 14512077642019602902, 2918876789),
  (`RhoFloor.Track114.scan_dimension, 6596032681018853511, 5449077163533635913, 1620193583),
  (`RhoFloor.Track114.plane_points, 2547484461436178757, 1817800037551621055, 2520601744),
  (`RhoFloor.Track114.lifted_planes, 16677929618091700551, 4530862063048617199, 3510405909),
  (`RhoFloor.Track114.two_gate_forest, 3864048966173998495, 9266947185704559765, 1283038210),
  (`RhoFloor.Track114.simultaneous_example, 10924596055146465328, 119241092179482796, 2244513610),
  (`RhoFloor.Track114.small_zero_log, 16488954380800363245, 8362326111091108903, 3310492826),
  (`RhoFloor.Track114.integer_cut, 7628261711756888254, 13124993151523329898, 1689954817)]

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
  unless hash ci.type == 3623073451 && hash body == 1356967211 do throwError "Master changed"
  let doc ← IO.FS.readFile "sketches/frontier_tracks/track114_seam24a_per_history_paired_mc_2n_forest_and_verifier_rank/TRACK114_BRIEF.md"
  let [_, tail] := doc.splitOn "## Ordered signatures\n\n```text\n" | throwError "Missing signatures"
  let [block, _] := tail.splitOn "\n```" | throwError "Signature terminator"
  let lines := (block.splitOn "\n").toArray
  unless lines.size == pins.size && source.size == pins.size && pins.size == 231 do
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
    if (`RhoFloor.Track114).isPrefixOf (privateToUserName n) && !names.contains n then
      throwError "Outside inventory {n}"
  for (n,ci) in env.checked.get.constants.map₂.toList do
    match ci with
    | .defnInfo _ | .thmInfo _ | .inductInfo _ | .ctorInfo _ | .recInfo _ | .quotInfo _ => pure ()
    | _ => throwError "Unexpected local declaration {n}"
  unless roots.size == 685 && names.size == 685 && names.contains cap do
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
  let stamp : UInt64 := 4278641293810169032
  let [front, tailText] := source.splitOn ("let stamp " ++ ": UInt64 := ")
    | throwError "Invalid source marker"
  let digest := hash (front ++ (tailText.dropWhile Char.isDigit).toString)
  unless digest == stamp do throwError "Audit source seal {digest}"
