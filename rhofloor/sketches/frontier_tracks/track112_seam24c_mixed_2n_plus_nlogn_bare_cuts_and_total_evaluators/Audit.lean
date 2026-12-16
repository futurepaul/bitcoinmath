import Lean
import RhoFloor.Frontier.Track112

open Lean Meta Elab Command

run_cmd do
  if (← getFileMap).source.contains ("#ex" ++ "it") then throwError "Early audit exit"

-- The shape and order of the proof tree are checked independently of the printer.
private def pins : Array (Name × Nat × UInt64 × UInt64 × UInt64 × UInt64) := #[
  (`RhoFloor.Track112.four_responses, 147, 17634568983471355808, 11156084977228025366, 16796198384119289130, 3209952988),
  (`RhoFloor.Track112.two_responses, 166, 15717954341583291889, 14880326930598688482, 1773198714450132991, 420637008),
  (`RhoFloor.Track112.merger_impossible, 164, 2951763759844640856, 1248570108176587364, 8541733640607296250, 1884289575),
  (`RhoFloor.Track112.excess_identity, 275, 8147303627354916948, 5908591590400244678, 2595093098547543603, 3934981177),
  (`RhoFloor.Track112.last_branches, 163, 14714711853216632925, 15414120315918708412, 8519079458629460995, 88131038),
  (`RhoFloor.Track112.reachable_pins, 303, 5666854185641302647, 13782529093845370422, 17051586511885098546, 224656384),
  (`RhoFloor.Track112.run_congr, 250, 18188965261397334147, 17297901072830715662, 11201568700442850401, 2297498958),
  (`RhoFloor.Track112.run_restrict, 292, 11478391223734894983, 6961490181879072694, 15556674032871752560, 2739416541),
  (`RhoFloor.Track112.compose_wire, 274, 16671526503515628941, 1564246158579960628, 6229224238247475275, 472454581),
  (`RhoFloor.Track112.menu_one_count, 158, 15775089672345229736, 11113772595307626119, 13439726846235403790, 1118077013),
  (`RhoFloor.Track112.tape_count, 207, 10215460361192589774, 9678764160639922798, 13185195604618658055, 3402708930),
  (`RhoFloor.Track112.variable_held, 221, 11401002237137745666, 3248397736313801001, 8368014179308152982, 1815863444),
  (`RhoFloor.Track112.unary_fire, 293, 16204931579349915833, 9981063404634678686, 9687565190797741514, 1245981898),
  (`RhoFloor.Track112.load_pins, 584, 7601607350315527685, 9231946216859331396, 8759826502155261249, 1772987367),
  (`RhoFloor.Track112.compressed_run, 697, 342979949042070884, 11847821007897743871, 11347716889670873682, 2950084453),
  (`RhoFloor.Track112.padding_eq, 182, 17108881048245392450, 3854936063716189768, 17698607067821345362, 441261156),
  (`RhoFloor.Track112.tape_member, 420, 17729901322319484068, 14854689767152196283, 2914928507704503540, 216637123),
  (`RhoFloor.Track112.sensitive, 207, 1127511469499047797, 539350972010838474, 2606742959224158913, 2460055298),
  (`RhoFloor.Track112.pin_hit, 247, 9877612511180432998, 15232625397715770443, 16629009249347837543, 405439804),
  (`RhoFloor.Track112.one_bit_factor, 120, 15089593882699576822, 5346868627224761455, 11659606248961659202, 3275490432),
  (`RhoFloor.Track112.first_merger, 630, 9320133877816271237, 3117052706190581136, 14825855544564875579, 2655975496),
  (`RhoFloor.Track112.thin_restrict, 424, 8845474972919931250, 13385803888620870797, 1015108932928153720, 1268244478),
  (`RhoFloor.Track112.no_large_merger, 539, 8302156912396124914, 15950405472432852655, 15281135600874584914, 93171928),
  (`RhoFloor.Track112.thin_mono, 170, 13162560582599959376, 17892387592579238341, 12477891075428006241, 3885622604),
  (`RhoFloor.Track112.last_k, 426, 13210356733969131640, 9237988413768172698, 617297127828826185, 204805315),
  (`RhoFloor.Track112.raw_thin, 151, 16950219706987684297, 3779215034499649134, 12802231211309363502, 3378776612),
  (`RhoFloor.Track112.mixed_lower, 308, 16990668890431808954, 15453412544647185979, 1693303593601687848, 1329634546),
  (`RhoFloor.Track112.restore, 191, 9915965882443362439, 12071656830335523941, 843388097794663925, 2280531049),
  (`RhoFloor.Track112.place_tests, 452, 7911444002671615940, 11261558655616166495, 283482384669450114, 1758196762),
  (`RhoFloor.Track112.missing_test, 222, 9427746100995549092, 13332656901705303738, 10407535493436347682, 1493268539),
  (`RhoFloor.Track112.diagonal_table, 282, 5881404245372253562, 16857293172703789208, 10961533325827432664, 1748226999),
  (`RhoFloor.Track112.menu_estimate, 236, 3607544627916292485, 1022222110987741818, 8480194899447905079, 1551500330),
  (`RhoFloor.Track112.log_slack, 71, 6955887437209589039, 5456037519020614387, 3743159055025249319, 1361058973),
  (`RhoFloor.Track112.mixed_diagonal, 188, 9297442156783261240, 12589412789589602939, 10991105600970042652, 417969287),
  (`RhoFloor.Track112.eventual_mixed, 187, 3066160693563460743, 16168130593978518853, 6815775264381248591, 2692884959),
  (`RhoFloor.Track112.parity_mux, 543, 16277360914516740544, 16202391223043043720, 6307866600128110614, 1903147327),
  (`RhoFloor.Track112.parity_charge, 129, 8012142372802741844, 15599717136026100306, 15137501475721767496, 1771265081),
  (`RhoFloor.Track112.one_unfrozen, 164, 4809244334319472839, 9245600036907118840, 14383598460118150589, 3289409564),
  (`RhoFloor.Track112.bernoulli_transform, 195, 1119842121238344258, 9102518567119728455, 3162054361944907507, 2097493423),
  (`RhoFloor.Track112.commitment_mean, 180, 1756068467491037553, 18328928092285124517, 9489498513857947638, 66836191),
  (`RhoFloor.Track112.chernoff, 261, 14728811932640830158, 17858192251777833920, 17026290669954443937, 2615681758),
  (`RhoFloor.Track112.union_price, 99, 16852795609533898936, 13044263583431485148, 3994379202477410430, 979504304),
  (`RhoFloor.Track112.union_decay, 101, 10361037227147922955, 3750418742851709257, 6386123639967651539, 3918905690),
  (`RhoFloor.Track112.sparse_choice, 482, 662579945583685882, 16495236327477482588, 7016538707909310668, 2268418093),
  (`RhoFloor.Track112.forcing_budget, 165, 16658490658593132784, 11078295398466504237, 7649957526642971745, 113318125),
  (`RhoFloor.Track112.absent_fraction, 241, 6446858521392020832, 13715552341165596455, 11586502122914735701, 1767398251),
  (`RhoFloor.Track112.fresh_prefix, 261, 4398348539457245452, 5195821207280206661, 16650187227062224315, 2043121768),
  (`RhoFloor.Track112.endpoint, 94, 17363541179756855954, 2488583635025039734, 8061654239457172395, 3708116366),
  (`RhoFloor.Track112.normalized_repair, 142, 8547504396430558232, 18031214264037865606, 15568306862234440462, 3162601891),
  (`RhoFloor.Track112.charge_schedule, 291, 2228165883901476447, 15865711171416362765, 13355994463070123067, 461775839),
  (`RhoFloor.Track112.oracle_lower, 317, 7189595763469929665, 3094896271735096118, 15393343389103144401, 3788722351),
  (`RhoFloor.Track112.both_menus, 489, 14052752415131499484, 6269067821843864489, 4700589808517120373, 2897866732),
  (`RhoFloor.Track112.normalized_small, 154, 16653658297445893620, 10448031794666506751, 7824624690430829979, 2168817683),
  (`RhoFloor.Track112.address_count, 351, 8738049593596894475, 10466983616621624763, 12287869509067096922, 1980355132),
  (`RhoFloor.Track112.tag_retrieval, 202, 3278347502686208468, 8601579283084590867, 2188794386712301606, 3914700251),
  (`RhoFloor.Track112.sentinel_injective, 118, 15573401977097021466, 9682776841196313268, 15285361452856894644, 323082072),
  (`RhoFloor.Track112.child_overhead, 134, 5799721580087359630, 16301699839048133941, 8257618050882044802, 2369108491),
  (`RhoFloor.Track112.width_ratio, 219, 11388660245508520609, 15605841140458965802, 4412569659521243038, 80906986),
  (`RhoFloor.Track112.shared_bottom, 243, 11814694712544437860, 9985427911328748840, 12833204946189425473, 539278642),
  (`RhoFloor.Track112.shared_time, 145, 6047035726119550897, 15570684245741630490, 2176361417823223289, 1421756659),
  (`RhoFloor.Track112.joint_gap, 133, 11287546816033104878, 2391203521400582570, 5979889538395527185, 2218906915),
  (`RhoFloor.Track112.advice_diverges, 422, 5243657089429857304, 2919791417087937864, 7326574214218793145, 1641099705),
  (`RhoFloor.Track112.cone_minimum, 290, 10619130330545263177, 9668016692561483996, 8899565454677964124, 1340795353),
  (`RhoFloor.Track112.simultaneous_minimum, 372, 7717619485104430242, 123992387326036496, 2451617618844369832, 2863665865),
  (`RhoFloor.Track112.xor_relay, 313, 14519136382362189064, 4258029116738545992, 11826591749222332904, 1829052652),
  (`RhoFloor.Track112.masked_copies, 227, 4825130962649277609, 12621188105796132918, 1702209743252907396, 1205677209),
  (`RhoFloor.Track112.local_crossing, 232, 6737936054612330378, 11507013406584766335, 9594599332902838966, 888220018),
  (`RhoFloor.Track112.relay_cost, 174, 17917452129256576474, 12810965537024545780, 6348268403620412628, 886207679),
  (`RhoFloor.Track112.lifetime_charge, 246, 11296096348688312886, 8566882166196471412, 16857167016570714192, 2471303320),
  (`RhoFloor.Track112.packet_lookup, 299, 4729128433059538613, 2490223450603855455, 13702321401313681812, 2357799972),
  (`RhoFloor.Track112.selector_alignment, 183, 2013165040083712820, 3409358754728672528, 10440187669656468045, 2863212514),
  (`RhoFloor.Track112.lookup_bills, 242, 4220664909239704981, 4023482908908815399, 16602899859845552027, 3722573998),
  (`RhoFloor.Track112.dfs_counts, 340, 10084804854585715178, 1756672931263119555, 12784614053380885062, 1133077855),
  (`RhoFloor.Track112.dfs_gap, 317, 14001564420791051049, 5121454246940166681, 10898936241893679346, 2876834774),
  (`RhoFloor.Track112.label_distance, 104, 2835725568981036069, 16893932808754914618, 14662694555224647545, 25596843),
  (`RhoFloor.Track112.uniform_projection, 310, 6148751158911279673, 5977715529269516572, 14101813861648209517, 1602591880),
  (`RhoFloor.Track112.narrow_piece, 158, 18301223735266755437, 17153239202520392670, 11980986966550432934, 1480713924),
  (`RhoFloor.Track112.adaptive_cover, 331, 2577509828940991854, 12145651842667246648, 3232298858929081185, 2354860236),
  (`RhoFloor.Track112.affine_masks, 129, 16061338691316039676, 10990922300332921557, 6061152478084252475, 1053847391),
  (`RhoFloor.Track112.truth_expansion, 199, 228898957120050642, 11813560427278691765, 1289843859986666431, 781804833),
  (`RhoFloor.Track112.exceptional_blocks, 211, 14547459758316586512, 11242651293253641400, 4077914590534860704, 119838455),
  (`RhoFloor.Track112.mask_mass, 221, 12749757133576861869, 3699130134456770187, 11547935033967919678, 2485854628),
  (`RhoFloor.Track112.approximation_mass, 263, 4701629136133840609, 7939277781410771027, 5940867552300372304, 2800954552),
  (`RhoFloor.Track112.global_errors, 185, 8560225664923362926, 4736508196967253103, 12676960195469065963, 3376514719),
  (`RhoFloor.Track112.multiplicity, 159, 13121329001076572994, 7862350687848782875, 15562636572583562544, 431196369),
  (`RhoFloor.Track112.local_counts, 355, 4739859219624659389, 16124211970223516482, 16191807572646841119, 1531276330),
  (`RhoFloor.Track112.free_errors, 170, 10507536104549537346, 9422811127394958981, 9921541530678296033, 1307640069),
  (`RhoFloor.Track112.prefix_walk, 246, 2687050776496380136, 5958541208076190624, 4335637498052449606, 2813040561),
  (`RhoFloor.Track112.singleton, 210, 17839411771448297183, 11055862481965329097, 15652788793902859694, 4179661161),
  (`RhoFloor.Track112.depth_three, 142, 2398946232574381116, 449361777481247909, 3524127968480941674, 3980291052),
  (`RhoFloor.Track112.depth_constants, 277, 8157538068649041358, 801461935320520760, 12581176298001010135, 1226422894),
  (`RhoFloor.Track112.depth_four, 322, 3116930398877011874, 5910333036079307873, 4302823605100819006, 2000691158),
  (`RhoFloor.Track112.row_partition, 143, 17723960072541675722, 14328392125075244623, 7945736039183805724, 640184125),
  (`RhoFloor.Track112.wire_ledger, 159, 14124430806266928416, 15737192555406442923, 16234309608796012601, 3953423895),
  (`RhoFloor.Track112.ten_bit_slack, 120, 10907299517145402492, 15597270540238948661, 7323654591317500581, 3997356140),
  (`RhoFloor.Track112.central_variance, 123, 17638081349919990104, 334087997796689961, 8332016094449794463, 612959796),
  (`RhoFloor.Track112.binomial_cut, 145, 6289194590928209546, 17271468078895248640, 7313608868424233119, 377998487),
  (`RhoFloor.Track112.weighted_ball, 146, 13042823430090766297, 6683978313666066828, 15311392988889112859, 3332042095),
  (`RhoFloor.Track112.hamming_ball, 169, 18408097469732377529, 12192025610715931995, 2942619184834364082, 2100567167),
  (`RhoFloor.Track112.approximation_gap, 333, 3971974387137302094, 12174339280947189498, 1818152706518318210, 1677817209),
  (`RhoFloor.Track112.or_masks, 383, 2829533471321155513, 14601603302436555061, 16589159777582561878, 2417715366),
  (`RhoFloor.Track112.or_degree, 263, 187434702115519778, 14123985673620130220, 15591430337567787313, 1493169902),
  (`RhoFloor.Track112.wide_level, 158, 800451927902891660, 11125600598584994169, 10714333436215003850, 3418025775),
  (`RhoFloor.Track112.joint_readout, 549, 12962971627619045839, 11574329421354465002, 2317062905041570969, 988700980),
  (`RhoFloor.Track112.fiber_average, 292, 1200997782587588590, 15267952852463414362, 1015644454109908298, 3314747868),
  (`RhoFloor.Track112.degree_density, 228, 10018663757272655321, 5401344650781775318, 14959033952770749589, 4232684107),
  (`RhoFloor.Track112.fiber_degree, 428, 9895666893770326588, 13344615844276833771, 3385891927110490477, 718068786),
  (`RhoFloor.Track112.cyclic_density, 522, 17070424438477103683, 11362900012576994954, 5584208897567174957, 2295217643),
  (`RhoFloor.Track112.cost_branches, 265, 15232642990243153147, 1554275416597571525, 7443330811454396271, 4279123555),
  (`RhoFloor.Track112.cost_counterexample, 86, 8595288367935972095, 14948135112139725766, 18144537227528165903, 3954678921),
  (`RhoFloor.Track112.walk_boundary, 163, 7011320583159251962, 10911891685514326843, 9572848959040624857, 1794098909),
  (`RhoFloor.Track112.shrink_step, 229, 15158059413935753269, 3002624630364517846, 10447312028333682212, 253300961),
  (`RhoFloor.Track112.lexicographic_repeat, 137, 15027352766199685379, 16464808265162774607, 12113259820099071751, 1369890767),
  (`RhoFloor.Track112.order_counterexample, 200, 12679761099852427693, 3456877215681038897, 11940265950097284448, 3187898462),
  (`RhoFloor.Track112.high_zero, 152, 4977564757773889003, 8438289373981855211, 17311317557007001180, 3338450323),
  (`RhoFloor.Track112.majority_default, 130, 10433538681222203359, 4643520924794758275, 13685500904831033104, 847537126),
  (`RhoFloor.Track112.packet_total, 155, 13512320186574182666, 6828996048343417811, 877289976456005357, 742264738),
  (`RhoFloor.Track112.arbitrary_positions, 424, 6720154705140905060, 11448191911868155860, 11896281616437697881, 474619180),
  (`RhoFloor.Track112.occupancy_card, 430, 6563844377393962224, 17939934155944480724, 14798249121109912431, 3149640617),
  (`RhoFloor.Track112.library_cost, 131, 14301864485673607100, 3797508706656389713, 14904021637540728178, 3464865277),
  (`RhoFloor.Track112.sparse_slack, 340, 10571730173239826100, 15817703501493484076, 5014407727824469214, 2650543692),
  (`RhoFloor.Track112.legal_bank, 196, 6808752518453215977, 3435271247470250745, 3069256799205842805, 3497543946),
  (`RhoFloor.Track112.exceptional_address, 125, 2797264463910560136, 77303034807657961, 11687900454425493172, 887447325),
  (`RhoFloor.Track112.odd_chain, 98, 9401139043418767343, 8360577793536005924, 7725067183769034915, 3572366945),
  (`RhoFloor.Track112.chain_degree, 140, 6527661336295190811, 8806408449777521434, 1582487562987244813, 826191255),
  (`RhoFloor.Track112.chain_upper, 106, 6118114736555945031, 2600980699532171263, 3181906109331658875, 558471172),
  (`RhoFloor.Track112.extension_degree, 449, 12396286504039119949, 13463542433575750763, 13260278774651324756, 3074350256),
  (`RhoFloor.Track112.pointer_multiplicity, 228, 11204811475332483334, 7858672841178220824, 16884781212289399269, 208158301),
  (`RhoFloor.Track112.update_hist, 180, 12745794213572416047, 7588564082824625096, 13466579925608266320, 3356785597),
  (`RhoFloor.Track112.histogram_sum, 189, 379396953555217158, 10816828029798462726, 14323490144473032125, 2784300390),
  (`RhoFloor.Track112.histogram_dp, 320, 9188780906904030005, 3285748194845057600, 4991941840071195730, 1144007725),
  (`RhoFloor.Track112.fair_truth_bit, 79, 15467685861536247898, 1278932648142364264, 14550440491570338277, 2924361509),
  (`RhoFloor.Track112.one_row, 296, 1480649234172212771, 13198609142481280232, 7722512683907320278, 2733018547),
  (`RhoFloor.Track112.modular_overflow, 535, 16101782630078983862, 1358989364418366557, 6369987330813574019, 2182426371),
  (`RhoFloor.Track112.pair_classification, 347, 4275466576089731267, 11853537610303697297, 7672786007075239579, 3188533741),
  (`RhoFloor.Track112.capacity_formula, 178, 13142797220639757696, 3919186244911137347, 10688118649041661928, 477069396),
  (`RhoFloor.Track112.normalized_capacity, 302, 5236999800237145841, 13137585077322656257, 5434341920905418911, 396921998),
  (`RhoFloor.Track112.tally_eq, 133, 10128011245970292398, 439311175867388600, 12086862526399949665, 117186302),
  (`RhoFloor.Track112.fallback_capacity, 138, 14564911772059362210, 4081439018748580288, 12403050555557162136, 388612429),
  (`RhoFloor.Track112.total_decoder, 377, 16572229687550966848, 15314090323303057555, 11010538326489874508, 763348946),
  (`RhoFloor.Track112.first_one, 341, 6790117090068054286, 346074504010587817, 9093031253839148719, 2795310581),
  (`RhoFloor.Track112.retag_count, 183, 5907245765094118161, 476255040623164877, 2299122383799266218, 3135448362),
  (`RhoFloor.Track112.switched_count, 463, 6464854567899508068, 4249408949835821683, 16506565155707732377, 4215711210),
  (`RhoFloor.Track112.exact_recovery, 96, 1079756191747368181, 7961160842656790019, 10079054536740744648, 1141138512),
  (`RhoFloor.Track112.switch_threshold, 315, 1797190989709933175, 5571447257760454506, 14385861854241621630, 531701196),
  (`RhoFloor.Track112.switch_gap, 188, 11363849584507888108, 5819481757640486281, 16821894957406625486, 500265404),
  (`RhoFloor.Track112.approximate_decision, 261, 2798861846870275458, 6713939712938441970, 12263219087577861664, 257542970),
  (`RhoFloor.Track112.sparse_prune, 353, 6538497235355317794, 13552535285279476610, 7412796206016240944, 155802776),
  (`RhoFloor.Track112.sharp_lookup, 369, 7012923680956676272, 11193809163225489439, 4890097289626833238, 209631244),
  (`RhoFloor.Track112.sharp_dfs, 173, 4087928657024081901, 5959989780141629208, 1982055772481884782, 812590102),
  (`RhoFloor.Track112.free_xor_price, 144, 11884954216378144304, 17623492555059014088, 5756319066476618035, 703651122),
  (`RhoFloor.Track112.replication_slack, 162, 9349149704371783113, 15463890380691956884, 5438073425679942276, 2671149754),
  (`RhoFloor.Track112.quarter_wire, 377, 8607584413477203302, 11951558564208651851, 2217132475815860576, 236975556),
  (`RhoFloor.Track112.cover_saving, 131, 4719730654431818724, 1737024443589111540, 4582593945829539997, 53886373),
  (`RhoFloor.Track112.prefix_cost, 328, 2793089667291381845, 7079781032131369455, 6760140902162214311, 844560800),
  (`RhoFloor.Track112.extension_slots, 159, 3925924873672104959, 8952906449042503816, 3601842352755406281, 1318858676),
  (`RhoFloor.Track112.sparse_obstruction, 681, 4127305260129690763, 4575064635610850940, 14125002466098110897, 3640713754),
  (`RhoFloor.Track112.real_mixed_price, 133, 8695677314966358423, 16933927374871056195, 15948445797664510494, 3363625955),
  (`RhoFloor.Track112.degree_log, 151, 5637449035232778618, 8982117917012960981, 2221632738939278252, 2401922977),
  (`RhoFloor.Track112.rank_degree, 286, 11843585889010190575, 13231146668563510888, 2581430737808803798, 463599374),
  (`RhoFloor.Track112.affine_solve, 401, 7368194687323551236, 3716058276391744626, 9521960117379586631, 3991794596),
  (`RhoFloor.Track112.projection_cover, 527, 14868763551072692728, 6371802385684741969, 8565775946449181902, 2408766023),
  (`RhoFloor.Track112.universal_mixed_lower, 332, 12466581584524477955, 2066907424745787560, 4581363628919713607, 3651204917),
  (`RhoFloor.Track112.comparator_price, 626, 18060482900703251283, 6250681433467293850, 8023324512452334003, 3267944871),
  (`RhoFloor.Track112.full_occupancy, 649, 1626277261760785019, 16542654354334280281, 1043590793311685811, 1015585729)]

private def inventory : Array (Name × Nat × UInt64) := #[
  (`RhoFloor.Frontier.Track112Wires, 103, 16789778204537923101),
  (`RhoFloor.Frontier.Track112Marks, 41, 8528372215754933388),
  (`RhoFloor.Frontier.Track112Diagonal, 28, 3368642209605392513),
  (`RhoFloor.Frontier.Track112Forcing, 25, 14992208994329662774),
  (`RhoFloor.Frontier.Track112Prices, 30, 393701192512156321),
  (`RhoFloor.Frontier.Track112Interpreter, 19, 5940710157083379817),
  (`RhoFloor.Frontier.Track112Cuts, 43, 13289053508779398809),
  (`RhoFloor.Frontier.Track112Singleton, 48, 2947321650458047157),
  (`RhoFloor.Frontier.Track112Depth, 25, 12993805892024716839),
  (`RhoFloor.Frontier.Track112Fibers, 14, 10444172268941639151),
  (`RhoFloor.Frontier.Track112Occupancy, 24, 8749913314799077435),
  (`RhoFloor.Frontier.Track112Folding, 50, 11836880918893117395),
  (`RhoFloor.Frontier.Track112Capacity, 32, 2434602697115180267),
  (`RhoFloor.Frontier.Track112Counts, 22, 3363883482363999413),
  (`RhoFloor.Frontier.Track112Scale, 12, 5002719092465614244),
  (`RhoFloor.Frontier.Track112Consequences, 20, 9916835166224583047),
  (`RhoFloor.Frontier.Track112, 1, 3941533238736360000)]

private def cap := `RhoFloor.Track112.track112_master_capstone

-- Adapted from the kernel traversal in Track 106. Include private declarations,
-- recursor right sides, constructors, definitions, and proof terms.
private def kernelClosure (env : Environment) (roots : Array Name) : IO (Std.HashSet Name) := do
  let mut todo := roots
  let mut seen : Std.HashSet Name := {}
  let mut base : Array Name := #[]
  let consts := env.checked.get.constants
  while !todo.isEmpty do
    let n := todo.back!
    todo := todo.pop
    if seen.contains n then continue
    seen := seen.insert n
    let some ci := consts.find? n | throw (IO.userError s!"Missing dependency {n}")
    todo := todo ++ ci.type.getUsedConstants
    match ci with
    | .defnInfo v => todo := todo ++ v.value.getUsedConstants
    | .thmInfo v => todo := todo ++ v.value.getUsedConstants
    | .opaqueInfo v => todo := todo ++ v.value.getUsedConstants
    | .inductInfo v => todo := todo ++ v.ctors.toArray
    | .recInfo v =>
      for rule in v.rules do todo := todo ++ rule.rhs.getUsedConstants
    | .ctorInfo _ | .quotInfo _ => pure ()
    | _ =>
      unless #[`propext,`Classical.choice,`Quot.sound].contains n do
        throw (IO.userError s!"Unapproved dependency {n}")
      base := base.push n
  unless base.size == 3 do throw (IO.userError "Missing standard assumption")
  IO.println s!"Closure {roots.size} roots {seen.size} constants {base.qsort Name.lt}"
  return seen

private def signatures (render : Bool) : MetaM Unit := withOptions
    (fun opts => ((opts.set `pp.maxSteps 500000).set `pp.deepTerms true).set `pp.explicit false) do
  let brief ← IO.FS.readFile "sketches/frontier_tracks/track112_seam24c_mixed_2n_plus_nlogn_bare_cuts_and_total_evaluators/TRACK112_BRIEF.md"
  let [_, text] := brief.splitOn "## Kernel signatures\n\n```text\n"
    | throwError "Missing signature block"
  let [recorded, _] := text.splitOn "\n```"
    | throwError "Missing signature end"
  let info ← getConstInfo cap
  let some body := info.value? true | throwError "Missing capstone"
  let mut todo := #[(info.type,body)]
  let mut remaining := recorded ++ "\n"
  let mut index := 0
  let mut seen : Std.HashSet Name := {}
  while !todo.isEmpty do
    let (ty,pf) := todo.back!
    todo := todo.pop
    if pf.isAppOfArity ``And.intro 4 then
      unless ty.isAppOfArity ``And 2 do throwError "Conjunction mismatch"
      todo := (todo.push (ty.appArg!,pf.appArg!)).push (ty.appFn!.appArg!,pf.appFn!.appArg!)
    else
      let .const n _ := pf | throwError "Expected a direct proof"
      let some (wanted,len,txt,explicit,kernel,proof) := pins[index]?
        | throwError "Unrecorded component {n}"
      unless n == wanted && !seen.contains n do throwError "Component order {n}"
      seen := seen.insert n
      let ci ← getConstInfo n
      unless ci.isTheorem && ty == ci.type && (← isDefEq ty (← inferType pf)) &&
          hash (reprStr ci.type) == kernel do throwError "Kernel type mismatch {n}"
      let some val := ci.value? true | throwError "Missing proof {n}"
      unless hash val == proof do throwError "Proof mismatch {n}"
      let line := (remaining.take len).toString
      unless line.length == len && hash line == txt do throwError "Signature mismatch {n}"
      if render then
        let raw ← withOptions (fun opts => opts.set `pp.explicit true) do
          return (← ppExpr ci.type).pretty 120
        let signature := s!"{n} : {(← ppExpr ci.type).pretty 116}\n"
        unless hash raw == explicit && signature == line do throwError "Rendering mismatch {n}"
      remaining := (remaining.drop len).toString
      index := index+1
  unless index == pins.size && index == 165 && remaining.isEmpty do throwError "Incomplete record"
  IO.println s!"PASS {index} ordered direct proofs, signatures and body hashes"

private def audit (render : Bool) : MetaM Unit := do
  signatures render
  let env := (← getEnv).setExporting false
  let mut roots := #[]
  let mut names : Std.HashSet Name := {}
  let mut source := #[]
  let mut privateCount := 0
  let mut modules := #[]
  let mut counts := #[]
  let mut seenThms : Std.HashSet Name := {}
  let listed := (pins.map Prod.fst).push cap
  for (m,size,digest) in inventory do
    let some idx := env.getModuleIdx? m | throwError "Missing module {m}"
    let data := env.header.moduleData[idx.toNat]!
    unless data.constNames.size == data.constants.size do throwError "Incomplete module {m}"
    modules := modules.push m
    counts := counts.push (data.constNames.size == size && hash (data.constNames.qsort Name.lt) == digest)
    for ci in data.constants, n in data.constNames do
      let some canonical := env.checked.get.constants.find? n | throwError "Missing kernel name {n}"
      unless ci.name == n && canonical.type == ci.type && canonical.value? true == ci.value? true do
        throwError "Inconsistent declaration {n}"
      if let .opaqueInfo _ := ci then throwError "Opaque declaration {n}"
      names := names.insert n
      roots := roots.push n
      if isPrivateName n then privateCount := privateCount+1
      if (declRangeExt.find? env n).isSome then
        if ci.isTheorem then
          unless listed.contains n && !seenThms.contains n do throwError "Unlisted theorem {n}"
          seenThms := seenThms.insert n
        else
          source := source.push n
  let _ ← kernelClosure env roots
  let reached ← kernelClosure env #[cap]
  for n in source do
    unless reached.contains n do throwError "Unused source declaration {n}"
  for m in env.header.moduleNames do
    if m.toString.startsWith "RhoFloor.Frontier.Track112" && !modules.contains m then
      throwError "Unexpected module {m}"
  for (n,_) in env.checked.get.constants do
    if (`RhoFloor.Track112).isPrefixOf (privateToUserName n) && !names.contains n then
      throwError "Untracked declaration {n}"
  unless counts.all id && modules.size == 17 && roots.size == 537 && seenThms.size == listed.size do
    throwError "Inventory mismatch"
  IO.println s!"PASS {modules.size} modules {roots.size} entries {names.size} distinct {privateCount} private {source.size} source non-theorems"

def main : IO Unit := do
  initSearchPath (← findSysroot)
  let imports := inventory.map fun (m,_,_) => ({module := m, importAll := true} : Import)
  let env ← importModules imports {} (trustLevel := 0) (level := .private)
  let _ ← (audit false).toIO {fileName := "Audit.lean",fileMap := default} {env := env}

run_cmd do
  let some pos := (← getRef).getPos? | throwError "Missing audit position"
  let some tail := (← getRef).getTailPos? | throwError "Missing audit tail"
  let source := (← getFileMap).source
  let [before,_] := source.splitOn ("def " ++ "main : IO Unit") | throwError "Expected one main"
  let env ← getEnv
  let input := Parser.mkInputContext source (← getFileName)
  let context := {env := env, options := ← getOptions : Parser.ParserModuleContext}
  let (_,afterMain,mainErrors) := Parser.parseCommand input context {pos := before.rawEndPos} {}
  unless !mainErrors.hasErrors && afterMain.pos == pos do throwError "Unexpected command after main"
  match Parser.runParserCategory env `term (tail.extract source source.rawEndPos) with
  | .error _ => throwError "Unexpected tail after audit"
  | .ok _ => pure ()
  let (_,state,errors) := Parser.parseCommand input context {pos} {}
  unless !errors.hasErrors && input.atEnd state.pos do throwError "Audit must be last"
  for (n,ci) in env.checked.get.constants.map₂.toList do
    match ci with
    | .defnInfo _ | .thmInfo _ => pure ()
    | .opaqueInfo _ => throwError "Opaque audit declaration {n}"
    | _ => throwError "Unexpected audit declaration {n}"
  let stamp : UInt64 := 9641266585008228351
  let [pre,post] := source.splitOn ("let stamp : " ++ "UInt64 := " ++ toString stamp ++ "\n")
    | throwError "Missing source seal"
  unless hash (pre ++ post) == stamp do throwError "Audit changed {hash (pre ++ post)}"
  let _ ← (audit true).toIO {fileName := "Audit.lean",fileMap := default} {env := env}
