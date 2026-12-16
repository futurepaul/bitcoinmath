import Lean
import RhoFloor.Frontier.Track119

-- Dependency traversal and final parser check adapted from Tracks 114 and 115.
open Lean Meta Elab Command

run_cmd do
  if (← getFileMap).source.contains ("#ex" ++ "it") then
    throwError "Unexpected early exit"

private def umbrella := `RhoFloor.Frontier.Track119
private def cap := `RhoFloor.Track119.track119_master_capstone

private def inventory : Array (Name × Nat × Nat × UInt64) := #[
  (`RhoFloor.Frontier.Track119, 1, 0, 8256882204540937904),
  (`RhoFloor.Frontier.Track119Collision, 7, 1, 2293790565134153694),
  (`RhoFloor.Frontier.Track119Credit, 49, 20, 16546017016881586952),
  (`RhoFloor.Frontier.Track119Density, 32, 16, 3170568965842262788),
  (`RhoFloor.Frontier.Track119Escape, 39, 11, 13261673336419411773),
  (`RhoFloor.Frontier.Track119Exchange, 21, 5, 2529373631027117331),
  (`RhoFloor.Frontier.Track119Filling, 23, 14, 2886108006730550554),
  (`RhoFloor.Frontier.Track119Filter, 21, 6, 10526596227785580641),
  (`RhoFloor.Frontier.Track119Grid, 23, 9, 3718197342609905700),
  (`RhoFloor.Frontier.Track119History, 18, 0, 5106208061193385790),
  (`RhoFloor.Frontier.Track119Margins, 26, 11, 8252109759264267442),
  (`RhoFloor.Frontier.Track119Mass, 24, 11, 7454498021968952995),
  (`RhoFloor.Frontier.Track119Plain, 29, 14, 10139964805863441700),
  (`RhoFloor.Frontier.Track119Predict, 7, 1, 14552722962949661961),
  (`RhoFloor.Frontier.Track119Rank, 30, 3, 3550011375591283604),
  (`RhoFloor.Frontier.Track119Rates, 44, 6, 10972364878850699035),
  (`RhoFloor.Frontier.Track119Scores, 17, 0, 181553733976057085),
  (`RhoFloor.Frontier.Track119Simulation, 32, 15, 3388111891204734167),
  (`RhoFloor.Frontier.Track119Sparse, 33, 2, 16903823530110639861),
  (`RhoFloor.Frontier.Track119Wide, 51, 13, 15225083697683366198)]

private def pins : Array (Name × UInt64 × UInt64 × UInt64) := #[
  (`RhoFloor.Track114.bit_cancel, 18402167840043831322, 10225426689790318392, 4293105946),
  (`RhoFloor.Track114.bit_square, 13932859761498482053, 8191197174626662925, 2116459165),
  (`RhoFloor.Track114.cross_term, 14827858783947346592, 10005636106364460959, 2954609422),
  (`RhoFloor.Track114.live_raw, 17705094695742127733, 9424071619420840260, 1835449263),
  (`RhoFloor.Track114.live_sub, 11592659525610147907, 8128907787630512262, 3188944415),
  (`RhoFloor.Track114.live_sum, 5727711321466456109, 4631157957689556305, 3293266301),
  (`RhoFloor.Track114.live_product, 817544178853864261, 15020114679232625346, 3813340616),
  (`RhoFloor.Track114.pin, 17464271156590196304, 4429469678061766168, 2327980166),
  (`RhoFloor.Track114.read_small, 7778001199431415382, 16837972223404283105, 482189571),
  (`RhoFloor.Track114.constant_subflat, 7239956418435344597, 1054434407267793225, 3197334164),
  (`RhoFloor.Track114.log_growth, 4974856273368793862, 13454065552766995229, 1511688527),
  (`RhoFloor.Track114.cyclic_clock, 9812022330069270294, 4390637030703518237, 1765353947),
  (`RhoFloor.Track114.cyclic_tree, 9529146978033729487, 13546285468489910145, 1130836887),
  (`RhoFloor.Track114.condition_uniform, 2449849139514338388, 14022971516063390573, 3638250669),
  (`RhoFloor.Track114.append_uniform, 1445328612445277464, 13759662000866112204, 1013397580),
  (`RhoFloor.Track114.fair_row, 8149775753064943349, 17400430193104453547, 493727806),
  (`RhoFloor.Track114.formal_fiber, 18107859880465364361, 13689767533822348543, 2649615998),
  (`RhoFloor.Track114.skip_free, 1102094199365657605, 10944694169437241046, 2323790964),
  (`RhoFloor.Track114.scan_dimension, 6596032681018853511, 5449077163533635913, 1620193583),
  (`RhoFloor.Track114.scan_weight, 6067115934096542991, 14512077642019602902, 2918876789),
  (`RhoFloor.Track114.common_fibers, 753564232298564589, 2133730648083510470, 922797373),
  (`RhoFloor.Track114.prune_level, 1619938985333694830, 6149327812663372897, 1631968941),
  (`RhoFloor.Track114.reverse_solution, 11564778609118341384, 8644669586230703664, 2155697739),
  (`RhoFloor.Track114.reverse_phase, 11838294229183403628, 1926898968345651313, 4181455086),
  (`RhoFloor.Track114.checked_trace, 18385549282925161937, 15180223579336053034, 893824421),
  (`RhoFloor.Track114.guessed_characters, 14435025477794889256, 3111437525999455621, 3522208392),
  (`RhoFloor.Track114.active_pin, 2282869091939961795, 14497117426326410907, 3398550495),
  (`RhoFloor.Track114.inactive_pin, 12882148485780048109, 4615343831441108690, 2096409305),
  (`RhoFloor.Track114.raw_reduction, 14783996859535284923, 12662171797599984150, 212631905),
  (`RhoFloor.Track114.inactive_substitution, 16420110033870604747, 12417537507255940417, 968445177),
  (`RhoFloor.Track114.history_dimension, 3052003486786528392, 9383640343056627244, 2288044064),
  (`RhoFloor.Track114.substitute_rows, 1380762723360524319, 1260981987683766433, 2973205035),
  (`RhoFloor.Track114.clause_gap, 334912730719025916, 16476691307637798728, 968090514),
  (`RhoFloor.Track114.routed_sound, 16511899947820090635, 17073526872884493522, 1865235001),
  (`RhoFloor.Track114.routed_witness, 11734751316564658008, 14581717504680969159, 4118858241),
  (`RhoFloor.Track115.single_slot, 699619199230943092, 4726944368004848573, 2234350325),
  (`RhoFloor.Track115.first_unique, 10426807776269252920, 3156263268963878275, 1385062259),
  (`RhoFloor.Track115.disjoint_odd, 12861073342001737513, 8884391168629604384, 2196782354),
  (`RhoFloor.Track115.funding_add, 13723019912211036233, 16137442374428170481, 2075243985),
  (`RhoFloor.Track115.funding_sub, 11130508365324197425, 13349987844442691063, 1359815001),
  (`RhoFloor.Track115.zero_step, 10927531862808140721, 17920185384199784995, 872145535),
  (`RhoFloor.Track115.common_zero, 8420291496043308636, 12629957676946320972, 990881123),
  (`RhoFloor.Track115.alternating_obstruction, 1198351866969582894, 147745367371995337, 257625891),
  (`RhoFloor.Track115.reverse_unique, 6438615897504468186, 8248602791247976832, 3003978729),
  (`RhoFloor.Track115.live_only, 15811321174126183214, 16410340256851259869, 1520897087),
  (`RhoFloor.Track115.projected_unique, 12360873000733380994, 4929113755227398457, 2578174009),
  (`RhoFloor.Track115.omitted_recovery, 3068003262177627639, 5340712521754921804, 3814007412),
  (`RhoFloor.Track115.row_identity, 15807870088684225551, 5214850291499345865, 3819401225),
  (`RhoFloor.Track115.mask_phase, 10724943033268361181, 7291819183334539536, 739179002),
  (`RhoFloor.Track115.insert_tests, 2902309287210632196, 12163493516866669879, 2803027472),
  (`RhoFloor.Track115.holder_clock, 17333099229619439055, 6056541318283464552, 75562417),
  (`RhoFloor.Track115.split_domains, 1368406145902062545, 4970010057992502515, 3231336533),
  (`RhoFloor.Track115.prune_sound, 3792159561135042583, 219874923597312839, 317577941),
  (`RhoFloor.Track115.second_success, 3391202670380598271, 8896891079207190148, 3794483441),
  (`RhoFloor.Track115.mass, 2927582607792879747, 11513423136319523705, 3290668859),
  (`RhoFloor.Track115.inverse_bins, 17285097695740233531, 14346136503009610489, 3281324477),
  (`RhoFloor.Track115.majority_optimal, 1397176026320484363, 16236534789378870858, 1813539704),
  (`RhoFloor.Track115.signed_intersections, 1557407147017881326, 1725054536688994659, 2168321378),
  (`RhoFloor.Track115.multitape_cutoff, 10163020787464185046, 7107840906637879054, 903605443),
  (`RhoFloor.Track115.hard_paths, 12828532319450840319, 5883861152994536653, 2028449853),
  (`RhoFloor.Track119.leading_drop, 2566964989056067387, 9592233295478921281, 509543350),
  (`RhoFloor.Track119.pivot_directions, 12547300098195913853, 13445493721515901543, 123965793),
  (`RhoFloor.Track119.affine_collision, 1743254737451480446, 17225566860267480462, 3184207952),
  (`RhoFloor.Track119.affine_target_mass, 14930621127997612644, 3651357680369706432, 2289354607),
  (`RhoFloor.Track119.round_payment, 6572264805924309100, 2109912937574714314, 157361328),
  (`RhoFloor.Track119.new_charge, 4948130240786046664, 13799489951363827238, 3354452682),
  (`RhoFloor.Track119.wide_prices, 12404461277877872795, 734034421024865885, 3850369194),
  (`RhoFloor.Track119.request, 2393620135923353203, 2287348117745205392, 2861083721),
  (`RhoFloor.Track119.decide_left, 10967867414649358582, 14075839454624571364, 1850297245),
  (`RhoFloor.Track119.combine, 10641364563948081102, 1930844082330795751, 2801766943),
  (`RhoFloor.Track119.process, 2378313602002264814, 2968660688294253746, 2133785652),
  (`RhoFloor.Track119.even_slots, 11147245592266026380, 10970279945147153561, 2613767818),
  (`RhoFloor.Track119.central_atom, 1189822646473925058, 9047233125433638130, 3555664743),
  (`RhoFloor.Track119.strict_integer, 13409936512437919957, 8824726693993113693, 2718330367),
  (`RhoFloor.Track119.filtered_budget, 5299289580659343811, 718758784154396238, 3122305033),
  (`RhoFloor.Track119.surviving_half, 10801274821292340241, 8973078200819883962, 1543488367),
  (`RhoFloor.Track119.dense_construction, 6187055529611663934, 538992831819009210, 3100796379),
  (`RhoFloor.Track119.plain_size, 2780461476024803503, 3956439624306850796, 4193876947),
  (`RhoFloor.Track119.coord_eval, 4286352939775881218, 17528502862982675376, 435106152),
  (`RhoFloor.Track119.hits, 2113607297213278632, 13237445440160233778, 1769131577),
  (`RhoFloor.Track119.many_masks, 17102051581618832224, 12321428962318418992, 1477185649),
  (`RhoFloor.Track119.outside_mask, 16709913556012553304, 1210093403168896839, 2593508099),
  (`RhoFloor.Track119.orthonormal, 17004732046681382335, 8678411079829865940, 3960225088),
  (`RhoFloor.Track119.vanishing_lines, 13516530271448766100, 1702139620735924970, 1873116294),
  (`RhoFloor.Track119.independent_square, 12647577982238227671, 15409259253954701570, 2042249466),
  (`RhoFloor.Track119.rank_zero_escape, 9672186428320019737, 6087573339632159228, 2864833852),
  (`RhoFloor.Track119.unary_escape, 721201312449604066, 1841979037086296499, 1963262599),
  (`RhoFloor.Track119.threshold_unaries, 13630154377238768574, 14257961886394914955, 726869992),
  (`RhoFloor.Track119.explicit_sizes, 3899626786287193861, 5399678932602633414, 2862040433),
  (`RhoFloor.Track119.error_threshold, 11353571707079815310, 1349545455779789052, 3093651389),
  (`RhoFloor.Track119.exchange, 14243618514041710421, 13611507201481991175, 2823674147),
  (`RhoFloor.Track119.common_completion, 7546438543200723736, 13139681778730607693, 2609615905),
  (`RhoFloor.Track119.independent_zeros, 4538180517359134537, 16696758001334180559, 3845605406),
  (`RhoFloor.Track119.basis_weight, 5011904171164332057, 9479568178860935380, 865646427),
  (`RhoFloor.Track119.coupled_weight, 12085587863574629961, 5880842913494158144, 587029062),
  (`RhoFloor.Track119.exchange_moment, 17195016141531381941, 10916217361389403402, 3131067121),
  (`RhoFloor.Track119.rare_split, 16645357966776210146, 14365785083550549281, 1132741254),
  (`RhoFloor.Track119.rare_count, 6397591014155408632, 758101185985804133, 728053853),
  (`RhoFloor.Track119.prefix_moment, 13196671506873765056, 6523833412245074269, 581576024),
  (`RhoFloor.Track119.sharp_envelope, 6642921604610869786, 4272629151430859838, 3742444437),
  (`RhoFloor.Track119.rounding_cost, 2281979636766317220, 15656010367542573885, 3642429958),
  (`RhoFloor.Track119.top_entries, 2087198234749911435, 10643225064598456174, 2822020568),
  (`RhoFloor.Track119.mark_size, 10210132206133352989, 7362323589277772929, 675983875),
  (`RhoFloor.Track119.greedy_step, 5387069112231175514, 2724290784853133012, 2885844637),
  (`RhoFloor.Track119.integral_fill, 8254807682044515193, 14573534507401411018, 3262569016),
  (`RhoFloor.Track119.realizability, 2503565624860702318, 13192755448439814866, 2682623064),
  (`RhoFloor.Track119.sorted_cuts, 8967348963612335009, 13184550299034950345, 4112519358),
  (`RhoFloor.Track119.filter_count, 1310751214877166415, 10529757957636656784, 1762586873),
  (`RhoFloor.Track119.local_to_dense, 2744271541086702139, 4464678984701840361, 2968567299),
  (`RhoFloor.Track119.clipped_mono, 16043593997497186143, 16572284033929867310, 2817458076),
  (`RhoFloor.Track119.clipped_cap, 13076484403046808765, 14657614894363784604, 2399340435),
  (`RhoFloor.Track119.dense_plain, 8887306522198597540, 8424538974865900527, 789602630),
  (`RhoFloor.Track119.rect_unit, 7716769536730707656, 13235285564813144580, 3910201801),
  (`RhoFloor.Track119.alternating, 10581750477156877292, 370082109811181638, 3892530249),
  (`RhoFloor.Track119.invisible, 7590191117863468143, 11538779042585671076, 3255858961),
  (`RhoFloor.Track119.global_criterion, 2055724211554387427, 8209280758131100236, 1880236641),
  (`RhoFloor.Track119.normalization_needed, 9022188865652132580, 302544569196732414, 2626764535),
  (`RhoFloor.Track119.cancellation, 11979204784094944666, 109041021036304842, 2693360721),
  (`RhoFloor.Track119.visibility, 1088872085727107883, 14224909996535910409, 4141792756),
  (`RhoFloor.Track119.either_route, 1669192296616829320, 5189551559556090764, 614452467),
  (`RhoFloor.Track119.bills_nonnegative, 10255000028375477489, 14226380477125414098, 2188743933),
  (`RhoFloor.Track119.leaf_budget, 17680800794793522215, 9255257328990097976, 2087416222),
  (`RhoFloor.Track119.all_histories, 6950194757522678328, 8766158498278436629, 163652046),
  (`RhoFloor.Track119.affine_case, 13166470058405263810, 6672497668481979728, 2158147393),
  (`RhoFloor.Track119.clock_gap, 17332591302562469815, 517485472933910365, 868375772),
  (`RhoFloor.Track119.williams_transfer, 13994590013841398497, 1833671273794036064, 475415009),
  (`RhoFloor.Track119.sharp_interval, 3447180204302619783, 3212439129488519878, 2185419897),
  (`RhoFloor.Track119.endpoints, 16361577903487947002, 2425683171592339206, 10623517),
  (`RhoFloor.Track119.phase_counts, 963127044274617546, 13294245302883933923, 3467638390),
  (`RhoFloor.Track119.probability_units, 10578386762316016890, 1368888907785059978, 1064302304),
  (`RhoFloor.Track119.switched, 3801588952705479411, 17754789099945187303, 638358148),
  (`RhoFloor.Track119.stream_cost, 5430876889538292336, 9915704655847131489, 991110738),
  (`RhoFloor.Track119.same_magnitude, 9498639962125727382, 7564437859126500695, 1678450608),
  (`RhoFloor.Track119.radius_floor, 8835083790378449024, 16074939405601867935, 3211782307),
  (`RhoFloor.Track119.clear_cross, 9741696951946206406, 292650189075015288, 652423594),
  (`RhoFloor.Track119.top_pair, 10246960652375224678, 12104693370254679050, 826067869),
  (`RhoFloor.Track119.peak_zero, 10480076394696644547, 979964782263272778, 572585628),
  (`RhoFloor.Track119.gram_cover, 4083977169345160290, 17811796248217896969, 3746541119),
  (`RhoFloor.Track119.point_mass, 12982490475674598262, 9438454593883140066, 3946400764),
  (`RhoFloor.Track119.filtered_mass, 15823357634060111814, 11262753645675561139, 1074421609),
  (`RhoFloor.Track119.low_degree_cases, 789983819474658422, 4109696720172116775, 1942544897),
  (`RhoFloor.Track119.condition_predecessor, 16061217099780142153, 14988764772016881947, 3129072844),
  (`RhoFloor.Track119.deterministic_collapse, 6092717324703287642, 13050726968493990712, 2142940641),
  (`RhoFloor.Track119.graph_threshold, 10195512107095516841, 11939859473195714149, 1432232168),
  (`RhoFloor.Track119.row_end, 10927003253253963228, 13257626214040203350, 1125904491),
  (`RhoFloor.Track119.slot_range, 5712269605084902008, 13400488263404203608, 2236698830),
  (`RhoFloor.Track119.slot_full, 17480501417642669749, 5911624201287911310, 3768311248),
  (`RhoFloor.Track119.plain_recurrence, 17809678793529048623, 5739641981713919832, 563914587),
  (`RhoFloor.Track119.plain_obstruction, 16658086254375668739, 7145139642900329035, 4158952983),
  (`RhoFloor.Track119.leading_one, 11714301102227019062, 6453182853868060654, 3999840464),
  (`RhoFloor.Track119.bent, 16626343334640302215, 516420133651338942, 3003121380),
  (`RhoFloor.Track119.pullback_energy, 12811698380172860271, 15236840099535738861, 1735658143),
  (`RhoFloor.Track119.arbitrary_decoder, 9835958561271523106, 7836894325330528282, 1311045775),
  (`RhoFloor.Track119.affine_cut, 6575396961028023148, 9064892041005136811, 264791486),
  (`RhoFloor.Track119.nonlinear_obstruction, 13949511209192550183, 9935663589651290625, 1585567603),
  (`RhoFloor.Track119.normalized_square, 13486545130621800430, 9362553598497464185, 3371725406),
  (`RhoFloor.Track119.on_rim, 11970320535488638663, 6508673542967382503, 1417276595),
  (`RhoFloor.Track119.extend_additive, 631258629135841267, 16326284475509096388, 2261340043),
  (`RhoFloor.Track119.reconstruct, 6953400419710266750, 3396846705360022077, 3041942640),
  (`RhoFloor.Track119.lift_sym, 2360012048167929302, 9797977454600640679, 1155339941),
  (`RhoFloor.Track119.pack_at, 13408259231627547799, 4445191884808104864, 2957510792),
  (`RhoFloor.Track119.other_ne, 5201955908837227942, 15750394073800048992, 1281657745),
  (`RhoFloor.Track119.recover_pair, 16902454441618070950, 13465689833770143448, 1712187799),
  (`RhoFloor.Track119.pack_injective, 249620832563471994, 18414705988911669520, 1247288127),
  (`RhoFloor.Track119.packed_iff, 15095095583492531097, 14649130299483196591, 2269513696),
  (`RhoFloor.Track119.rank_certificate, 14095178139195951820, 3040147656478726551, 23265918),
  (`RhoFloor.Track119.rate_identity, 4231608527978935772, 8976243946590315760, 2415351796),
  (`RhoFloor.Track119.upper_power, 8794921723789204047, 6713690402076411595, 1436711655),
  (`RhoFloor.Track119.neg_power, 562539410379554964, 3788840912206681616, 3578954452),
  (`RhoFloor.Track119.lower_power, 8688896364876071681, 6016484670280430834, 2623230063),
  (`RhoFloor.Track119.growth_bounds, 11323673141016488688, 4443498996792900672, 1176661422),
  (`RhoFloor.Track119.rational_slack, 2669791142598082866, 6101786664181247864, 3577708945),
  (`RhoFloor.Track119.contraction, 2760414335204782677, 14067915693212505397, 1563296630),
  (`RhoFloor.Track119.exchange_powers, 6271729608362909149, 13585562861623885810, 885572898),
  (`RhoFloor.Track119.swap_quad, 12346175309106441073, 11116238711993609425, 2975850296),
  (`RhoFloor.Track119.factor_score, 11334675087217349268, 3549190776718038240, 269160241),
  (`RhoFloor.Track119.completion_symmetric, 13100768137588546036, 6360066468479895559, 996078650),
  (`RhoFloor.Track119.trace_shift, 6540856507970866984, 14870769822291378836, 2507004019),
  (`RhoFloor.Track119.flip_difference, 463795972804363307, 10349001117204854438, 3100218739),
  (`RhoFloor.Track119.rectangle_test, 15391026864478207185, 8723108336574077120, 1058633073),
  (`RhoFloor.Track119.sparse_margins, 6412461841723858736, 9903976902408452629, 1924107327),
  (`RhoFloor.Track119.margins_agree, 1522975243419739746, 8959751910766033163, 2940381993),
  (`RhoFloor.Track119.sparse_join, 6893493194710085341, 7383382993927443511, 532127754),
  (`RhoFloor.Track119.robust, 4182866521700483705, 4524063542392899839, 2881606404),
  (`RhoFloor.Track119.mean_translate, 1617722236187334623, 13719746716698566949, 449623113),
  (`RhoFloor.Track119.projection_additive, 2907576138339266306, 14947886465354636549, 3975175137),
  (`RhoFloor.Track119.fixed_projection, 8341787589683007975, 890456018518626665, 248498721),
  (`RhoFloor.Track119.projected_criterion, 12300021099607308503, 8125539263561512534, 3630806373),
  (`RhoFloor.Track119.sorted_pointer, 4050092556815450275, 3487048427757859558, 1743888588),
  (`RhoFloor.Track119.grouped_pairs, 14914798653993678432, 11872895135771713462, 1342074386),
  (`RhoFloor.Track119.hierarchy_grid, 928504936913087419, 5949320413444510330, 1670662540),
  (`RhoFloor.Track119.sparse_edges, 4390955298240178640, 15937038161390845139, 2194891622),
  (`RhoFloor.Track119.third_test, 8650283933069000673, 12549566568000607874, 4177925383),
  (`RhoFloor.Track119.embeds_add, 10194915940091300654, 9416709548355495564, 2237502981),
  (`RhoFloor.Track119.sparse_obstruction, 751974239191237620, 18159738645491048236, 2176588174),
  (`RhoFloor.Track119.sparse_parameters, 2729400142801233616, 8495117379166117640, 4002649105),
  (`RhoFloor.Track119.prefix_cost, 18384179909429646085, 6203732608867977379, 3043564541),
  (`RhoFloor.Track119.pin_rank, 8047885038042255139, 2232192121743832022, 3420601193),
  (`RhoFloor.Track119.suffix_degree, 12409340403474811866, 14035532367173405605, 2353584250),
  (`RhoFloor.Track119.wide_restriction, 1908818174272353195, 15543237238267109367, 1937320296),
  (`RhoFloor.Track119.wide_bound, 13857049439319847779, 17341543296786046999, 1077544276),
  (`RhoFloor.Track119.unbounded_width, 16983298491688587188, 16460943780951345446, 2477728384),
  (`RhoFloor.Track119.fanout_examples, 7305811083446677457, 16454522941048445943, 877474368)]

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
  let expected := if roots == #[cap] then 30370 else 30455
  unless seen.size == expected do throw (IO.userError s!"Closure changed {seen.size}")
  if printText then IO.println s!"Closure {seen.size} constants, assumptions {base.qsort Name.lt}"

private def checkProof (printText : Bool) (env : Environment) (source : Std.HashSet Name) : MetaM Unit := do
  let some ci := env.checked.get.constants.find? cap | throwError "Missing master"
  let some body := ci.value? true | throwError "Missing master body"
  unless hash ci.type == 3107207273 && hash body == 1717562429 do throwError "Master changed"
  let doc ← IO.FS.readFile "sketches/frontier_tracks/track119_seam26a_wide_bypass_deg_kill_paired_mc_and_signed_margins/TRACK119_BRIEF.md"
  let [_, tail] := doc.splitOn "## Ordered signatures\n\n```text\n" | throwError "Missing signatures"
  let [block, _] := tail.splitOn "\n```" | throwError "Signature terminator"
  let lines := (block.splitOn "\n").toArray
  unless lines.size == pins.size && source.size == pins.size && pins.size == 203 do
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
      | .defnInfo _ | .thmInfo _ | .inductInfo _ | .ctorInfo _ | .recInfo _ => pure ()
      | _ => throwError "Unexpected module declaration {n}"
      let .thmInfo _ := ci | continue
      if !isPrivateName n && (Lean.declRangeExt.find? env n).isSome && n != cap then
        if source.contains n then throwError "Duplicate {n}"
        source := source.insert n
    roots := roots ++ data.constNames
  for m in env.header.moduleNames do
    if m.toString.startsWith umbrella.toString && !mods.contains m then throwError "Extra module {m}"
  for (n,_) in env.checked.get.constants do
    if (`RhoFloor.Track119).isPrefixOf (privateToUserName n) && !names.contains n then
      throwError "Outside inventory {n}"
  for (n,ci) in env.checked.get.constants.map₂.toList do
    match ci with
    | .defnInfo _ | .thmInfo _ | .inductInfo _ | .ctorInfo _ | .recInfo _ => pure ()
    | _ => throwError "Unexpected local declaration {n}"
  unless roots.size == 527 && names.size == 527 && names.contains cap &&
      numPrivate == 158 && mods.size == 20 && source.size == 143 do
    throwError "Unexpected kernel inventory {roots.size} / {names.size}"
  if printText then IO.println s!"PASS {mods.size} modules, {names.size} declarations ({numPrivate} private)"
  -- Imported lemmas are cited directly, without generating aliases.
  for (n,_,_,_) in pins do
    if (`RhoFloor.Track114).isPrefixOf n || (`RhoFloor.Track115).isPrefixOf n then
      let some (.thmInfo _) := env.checked.get.constants.find? n | throwError "Expected theorem {n}"
      source := source.insert n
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
  let stamp : UInt64 := 871211161446823970
  let [front, tailText] := source.splitOn ("let stamp " ++ ": UInt64 := ")
    | throwError "Invalid source marker"
  let digest := hash (front ++ (tailText.dropWhile Char.isDigit).toString)
  unless digest == stamp do throwError "Audit source seal {digest}"
