import Lean
import RhoFloor.Frontier.Track105

-- Audit traversal and dual signature checks adapted from Tracks 97, 101 and 102.
-- Ordered direct components. Pins include the rendered length, ordinary text,
-- fully explicit text and the complete constructor representation of the type.
private def typePins : Array (Lean.Name × Nat × UInt64 × UInt64 × UInt64) := #[
  (`RhoFloor.Track105.cubic_star, 80, 7331489896228121303, 10732283986151770413, 12330788466619282346),
  (`RhoFloor.Track105.adaptive_witness, 286, 11240319615091336712, 17041243109364587010, 15971328818726549133),
  (`RhoFloor.Track105.adaptive_layout, 509, 6347445686261953242, 14649977742136710523, 219557064922376886),
  (`RhoFloor.Track105.all_shifts, 896, 2084129035413166309, 2151576707014657641, 9910484570239789431),
  (`RhoFloor.Track105.endpoint_isolation, 112, 2939682577595070589, 11739699748920029473, 14533807732136600209),
  (`RhoFloor.Track105.residual_character, 428, 5502456753342782953, 15538054613928600991, 18057563484042919194),
  (`RhoFloor.Track105.lookup_count, 483, 8691896335969147618, 9489279052464591084, 4558313619613668643),
  (`RhoFloor.Track105.paired_index, 573, 8038779288100659872, 10280621884394151555, 11955588125119597743),
  (`RhoFloor.Track105.lookup_cost, 283, 12362263812891014892, 12262991842186067928, 15807887804816163524),
  (`RhoFloor.Track105.prefix_savings, 126, 11597038726337396672, 12919726311770491830, 6425101830668070033),
  (`RhoFloor.Track105.eliminate_trace, 722, 10924557900186831134, 9822735069291935264, 8738776294596331642),
  (`RhoFloor.Track105.dual_size, 467, 14650558749151895054, 1226617108615274442, 16082173608095994041),
  (`RhoFloor.Track105.triangular_count, 986, 2667316558806734755, 6930384001567918678, 14306706843793315183),
  (`RhoFloor.Track105.saving_clock, 220, 5682705498842427960, 11331856026009345806, 2092457389434624053),
  (`RhoFloor.Track105.all_flat_witness, 215, 14317374615964652744, 17404472974462864026, 17832042563899538819),
  (`RhoFloor.Track105.projection_transfer, 152, 6893135775032497116, 9692863716258245316, 242592386991935586),
  (`RhoFloor.Track105.code_volume, 130, 9387961385380802032, 18153641496509526207, 12006628168190849236),
  (`RhoFloor.Track105.distance_union, 443, 16747310567178812465, 2440005519960934117, 9862162462994232327),
  (`RhoFloor.Track105.changed_anchor, 428, 15657036663519344341, 12099956237109315794, 2668910707227280983),
  (`RhoFloor.Track105.active_variation, 152, 10395188714527508257, 12463231128349355695, 5174357607884207379),
  (`RhoFloor.Track105.variation_rank, 548, 16116578297760284353, 13842920087275761281, 16641440543228698736),
  (`RhoFloor.Track105.difference_failures, 292, 18395892639729101778, 1162508745531742737, 8402106681606249828),
  (`RhoFloor.Track105.bank_bill, 286, 11547362601929823013, 17976023809221654487, 2291645037783785907),
  (`RhoFloor.Track105.specified_failures, 387, 17892960365412386843, 7732052147876998177, 14290533729920202643),
  (`RhoFloor.Track105.failure_union, 431, 14381278892678598086, 17886999655793447622, 14171858299576070061),
  (`RhoFloor.Track105.batch_exponent, 108, 5535322354049819304, 13956567425674916538, 12681832024841168643),
  (`RhoFloor.Track105.compressed_bank, 420, 2305211562417426098, 13574876598667845325, 2502586866100946073),
  (`RhoFloor.Track105.unconditioned_activity, 320, 283855351094340137, 11275155269812747723, 10570136040227010180),
  (`RhoFloor.Track105.frozen_source, 360, 17278745597090983179, 17570604842726951778, 1646547173363102912),
  (`RhoFloor.Track105.scales_bill, 262, 704456286820153654, 9799131928561622282, 6355625626426392815),
  (`RhoFloor.Track105.compression_step, 294, 13116849260005596873, 4170405872133225476, 14765094364394958246),
  (`RhoFloor.Track105.missed_level, 453, 9019871085497202381, 9663239483690475984, 9583426729730085363),
  (`RhoFloor.Track105.active_failure_bound, 603, 5819642351245565632, 7367884683179662502, 8313001124596616571),
  (`RhoFloor.Track105.support_split, 157, 4104569078328479888, 4366247012724116865, 11151145002273711888),
  (`RhoFloor.Track105.support_partition, 233, 16472869056650844688, 1159963020978430026, 791186999003806216),
  (`RhoFloor.Track105.automatic_line, 218, 8687098163947896377, 224150231112694724, 16683361818562721872),
  (`RhoFloor.Track105.rank_losses, 436, 16739152631116160703, 13782939684650054649, 6072966252042237144),
  (`RhoFloor.Track105.affine_inventory, 121, 11214586863081221783, 844303916463253051, 5286759933128271601),
  (`RhoFloor.Track105.branch_correct, 266, 17469388668074252915, 11737813099997834567, 14291069517550292273),
  (`RhoFloor.Track105.branch_witness, 382, 9974127436106246229, 5077664993345422371, 5240815851820773997),
  (`RhoFloor.Track105.masks_checked, 106, 15264906766546817652, 8450646695587023587, 2700071991059943692),
  (`RhoFloor.Track105.tagged_identity, 129, 9257375417791509800, 2950314369521227452, 10841434828007731668),
  (`RhoFloor.Track105.multiplexer, 166, 8242956868020681281, 8275904565134068154, 3900933716808281549),
  (`RhoFloor.Track105.every_clause, 320, 13872259943054824597, 5961593947457858126, 1241497275392062703),
  (`RhoFloor.Track105.omitted_clause, 256, 14396126911709526603, 9219394201323645099, 4883496419544792182),
  (`RhoFloor.Track105.aggregate_selector, 298, 12187433184299086164, 8673995307906593355, 13945057782762124108),
  (`RhoFloor.Track105.selector_sound, 368, 16759854941032450929, 1284603849019922324, 11682973511694104306),
  (`RhoFloor.Track105.per_clause_failure, 350, 8863238641164692428, 8634554734079152748, 293044475624776850),
  (`RhoFloor.Track105.first_crossing, 204, 13963237714171484012, 454869805677754927, 15985023088939211939),
  (`RhoFloor.Track105.amplification_boundary, 254, 11483911697653160643, 12576609725403317329, 4784575221616678225),
  (`RhoFloor.Track105.scan_example, 192, 647163065489911966, 16948933851232811163, 14440748413586822570),
  (`RhoFloor.Track105.direct_copies, 107, 17752581718924017179, 11445013603779537896, 8378887744019643296),
  (`RhoFloor.Track105.tagged_verified, 280, 12383322853268193924, 16959234321834441402, 5890779217099482146),
  (`RhoFloor.Track105.total_scan, 343, 333884650257272912, 15693079724256537109, 14478589459819786721),
  (`RhoFloor.Track105.degree_base, 159, 6227199574389684607, 3628560773433386387, 7785169323537944255),
  (`RhoFloor.Track105.degree_step, 221, 4999543368218636492, 12837176182785392923, 10520724131803987873),
  (`RhoFloor.Track105.degree_sum, 222, 15010686525017239920, 9190595274102627369, 9461054692745113492),
  (`RhoFloor.Track105.degree_shift, 202, 6715917463841338059, 14236583947666771995, 4450078599636908546),
  (`RhoFloor.Track105.degree_scale, 217, 13755609688529302701, 14911725517279218485, 1415284255493165169),
  (`RhoFloor.Track105.degree_product, 234, 2406764756360147630, 4637122489606152496, 1568727042707914430),
  (`RhoFloor.Track105.quad_coordinate, 297, 2350889858110040240, 6117416564197958355, 18389495808162456545),
  (`RhoFloor.Track105.degree_const, 148, 5967726713274608528, 14335126543408609353, 18202126442949901189),
  (`RhoFloor.Track105.system_degree, 255, 10582902346108456657, 5557460810974013770, 16779698227650209554),
  (`RhoFloor.Track105.cube_parity, 275, 6109593459992270560, 6757295054312360325, 11603500890248645536),
  (`RhoFloor.Track105.sign_sum, 158, 4927140631214767131, 3370878966351052163, 11298781713248908420),
  (`RhoFloor.Track105.orthogonal, 264, 3691480082284332047, 5480548351529072883, 2037064964905484957),
  (`RhoFloor.Track105.local_walsh, 202, 8282535525133001139, 9250290848707052310, 15769344789240185347),
  (`RhoFloor.Track105.phase_product, 182, 5183483066132373987, 15665709278086796619, 9318970036788998784),
  (`RhoFloor.Track105.trace_unique, 236, 12869727835236537528, 14545165806253212596, 921676642688312722),
  (`RhoFloor.Track105.affine_factor, 809, 13320562699629170162, 9323641007427458873, 2062004920946077319),
  (`RhoFloor.Track105.walsh_trace, 695, 1846313035697730276, 9454679764022344664, 8078328213536195069),
  (`RhoFloor.Track105.exact_count, 830, 5524661499093706849, 13792566239752365419, 16044570804367336763),
  (`RhoFloor.Track105.dual_dimension, 395, 1750983893554480916, 13832186680313617894, 678595538532257503),
  (`RhoFloor.Track105.nonempty_fiber, 298, 10587147207774376569, 4686784909837986557, 6963855505856623709),
  (`RhoFloor.Track105.trace_coordinates, 317, 7661468207012463514, 17564607693215353109, 7328934574894888088),
  (`RhoFloor.Track105.raw_equation, 705, 1996498348251330598, 4816477744468517750, 11088414002533824557),
  (`RhoFloor.Track105.row_coordinates, 571, 11234371375776525533, 8728152094851730060, 13124892999562531927),
  (`RhoFloor.Track105.primal_coordinates, 443, 16978649387092998069, 12666379264392485293, 8623035761040545360),
  (`RhoFloor.Track105.ones_recovery, 185, 1482189177477658287, 5239360288048987568, 17107555255021129324),
  (`RhoFloor.Track105.recursive_count, 989, 15464730160615737472, 12686302883578928914, 17071025026523391046),
  (`RhoFloor.Track105.outside_span, 407, 13374718201974675056, 7507562866684083628, 3808228337262460722),
  (`RhoFloor.Track105.primal_sum, 528, 2761929198824100682, 12692974997246514768, 7229230572252845405),
  (`RhoFloor.Track105.stable_trace, 732, 12671004003106723324, 16779605585786274385, 12322217589912500496),
  (`RhoFloor.Track105.four_terms, 108, 15954720341909604495, 10593269332122286393, 18343685825855739581),
  (`RhoFloor.Track105.weighted_expansion, 354, 12628327331647175505, 4795861811077348684, 13225612535273757),
  (`RhoFloor.Track105.terminal_charge, 157, 5836386344145037856, 1491627281791901662, 17466444783501910463),
  (`RhoFloor.Track105.choose_counter, 210, 16434985604834255721, 6440876633190807312, 997755759630363186),
  (`RhoFloor.Track105.bilinear_bias, 287, 15141670981949752272, 4167601992520874270, 7238742242526602041),
  (`RhoFloor.Track105.fourier_indicator, 322, 7417735922508472218, 7223091104330253828, 17374475886689530586),
  (`RhoFloor.Track105.low_rank_count, 230, 8668730347314426083, 3886731690973751405, 5137306904880519287),
  (`RhoFloor.Track105.fourier_split, 283, 6248336180813662755, 8761096605661832173, 7119115705872649652),
  (`RhoFloor.Track105.product_readout, 366, 18298717778936292002, 5688640119671387919, 11147668921123155652),
  (`RhoFloor.Track105.triple_readout, 409, 3115394450171205462, 8477585239942155083, 1552279866832749162),
  (`RhoFloor.Track105.endpoint_selector, 102, 15092935465856395995, 14320072692698180881, 14348625679492938191),
  (`RhoFloor.Track105.leading_union, 231, 15928213076088263605, 11171226997272685016, 4796677136360534584),
  (`RhoFloor.Track105.leading_coefficient, 311, 36921794791623014, 83853108972797689, 4930737669843502663),
  (`RhoFloor.Track105.deficiency_mono, 212, 3268249337372113506, 7416772714273411343, 5274478492377418643),
  (`RhoFloor.Track105.overlapping_candidates, 127, 5250198378545873639, 17801068544552449082, 1584350667268939678),
  (`RhoFloor.Track105.distinct_extensions, 247, 10392553209122714938, 811650352442275647, 7607729534886484229),
  (`RhoFloor.Track105.deficient_failure, 277, 173779503733730053, 9004323704840170525, 4080370622899268356),
  (`RhoFloor.Track105.union_count, 351, 5619282845989049780, 14843572125091155512, 3181078540765936640),
  (`RhoFloor.Track105.pivot_growth, 408, 16407956660611914914, 10443936129079288181, 17832396000814213898),
  (`RhoFloor.Track105.selector_span, 346, 6153739723797289339, 12499135644176123177, 2422314142716806934),
  (`RhoFloor.Track105.growth_example, 189, 8864820394181683958, 16825231331138573148, 6584050540793754741),
  (`RhoFloor.Track105.integer_checks, 146, 7406312244200734116, 7086967449407980934, 3704424040877198399),
  (`RhoFloor.Track105.rank_fractions, 117, 1887948492342714768, 17112463466525185773, 439536193435454792),
  (`RhoFloor.Track105.terminal_bound, 133, 2049789668599017636, 1151308686979289398, 13890780354168003886),
  (`RhoFloor.Track105.split_bound, 276, 10953830212986234252, 11002306148111307965, 17487331099790859894),
  (`RhoFloor.Track105.tree_bound, 478, 454056449580305521, 1148962266949040271, 1154261128763233224),
  (`RhoFloor.Track105.primal_dual, 136, 15711166650029777918, 18357334454986944890, 11723086465825641880),
  (`RhoFloor.Track105.ratio_window, 170, 2763611505230979655, 6831081880910598832, 14406133213689079673),
  (`RhoFloor.Track105.fixed_coins, 291, 16771436226232524643, 8330012966050605733, 8180903863939442348),
  (`RhoFloor.Track105.query_union, 227, 2794878432887533054, 2042355261239729970, 18410030093800082650),
  (`RhoFloor.Track105.randomized_rational, 903, 4814496624986610225, 623155102459181818, 14368566518485659856),
  (`RhoFloor.Track105.slice_exclusion, 180, 3087637745905159746, 13538922118432092183, 12427001582728220991),
  (`RhoFloor.Track105.agreement_witness, 260, 14314569920895873562, 9047412290108880479, 1535024559450677937),
  (`RhoFloor.Track105.rank_subadditive, 385, 2368243894019659529, 2397326519878003133, 7347386626383231936),
  (`RhoFloor.Track105.low_rank_coset, 573, 12149760092453472815, 2856605316958651133, 2143234489246792681),
  (`RhoFloor.Track105.pivot_rank, 393, 17624986354915741772, 6735893039257407210, 5871055641868475544),
  (`RhoFloor.Track105.restricted_products, 668, 15384954286889232813, 12333791949330260964, 14541449715935290510),
  (`RhoFloor.Track105.light_masks, 567, 3160786421155046522, 15687555611157266403, 1941912588051031144),
  (`RhoFloor.Track105.triple_collision, 595, 6928623053709754850, 10319668905586494420, 12583677581386815544),
  (`RhoFloor.Track105.triple_union, 501, 11533104961770508705, 14515494567171647855, 2984080753813219773),
  (`RhoFloor.Track105.rank_collision_example, 118, 15598797552868937199, 1446533305214088482, 10008135386410078441),
  (`RhoFloor.Track105.combine_ratios, 318, 17660566724893787937, 2428921236723136122, 6516485896780525971),
  (`RhoFloor.Track105.odd_character_fit, 337, 17614811495210620627, 6425217798968035732, 7049259270032569831),
  (`RhoFloor.Track105.binary_sum, 207, 5503614908799436064, 15792703804825341501, 13697568591929319241),
  (`RhoFloor.Track105.marker_fit, 451, 15887469104195326568, 12876747298108315133, 12741854469021056555),
  (`RhoFloor.Track105.four_fit, 502, 15005201896291678391, 10733172980488626499, 3108540303131055783),
  (`RhoFloor.Track105.complementary_fit, 465, 3556971818778890414, 12284058159473866242, 15203064656498651758),
  (`RhoFloor.Track105.weight_character, 218, 16680869588722371408, 7295742845637475419, 5924635362181677927),
  (`RhoFloor.Track105.common_direction_bound, 1294, 809284150997652683, 16239752157859153976, 1183155393845827064),
  (`RhoFloor.Track105.parity_character, 200, 17492459046431985109, 3172084985710472679, 9031213305383824755),
  (`RhoFloor.Track105.parity_degree, 825, 7339159727870339220, 671248022134086145, 5911726398281421820),
  (`RhoFloor.Track105.toggles, 290, 12507637575689044068, 18184952295591964660, 1499578005140857538),
  (`RhoFloor.Track105.parity_recovery, 163, 3502808293238616694, 11035533072965962555, 12515184607382803470),
  (`RhoFloor.Track105.carry, 151, 5635689270186307322, 1571526618048907872, 5466625310101052309),
  (`RhoFloor.Track105.trit_recovery, 129, 9320168044220027059, 18047320228750051664, 16975965290136555720),
  (`RhoFloor.Track105.trit_phase, 234, 8410147318885805597, 4936281001104408944, 2425928397888689982),
  (`RhoFloor.Track105.eight_reads, 268, 15799296692721626517, 8787437713602709102, 18000591665001510590),
  (`RhoFloor.Track105.phase_square, 189, 3742939549973315989, 10234629932483322308, 2980721906989187768),
  (`RhoFloor.Track105.direction_loss, 542, 742818719583003263, 6607872965673401390, 2210143748814749744),
  (`RhoFloor.Track105.odd_word, 184, 10101615289218262203, 15496607226572859978, 6341602425151540025),
  (`RhoFloor.Track105.permutation_obstruction, 363, 8158045440310799294, 1239443456596972845, 17923816439725248816),
  (`RhoFloor.Track105.combined_cost, 116, 2726026712606911317, 16879487477326675430, 13881821590767024336),
  (`RhoFloor.Track105.combined_witness, 180, 8088193335407083980, 1004645656488859528, 7175696211093477389),
  (`RhoFloor.Track105.trit_split, 290, 6299551262098514440, 1372798698150065257, 17021927794117211169),
  (`RhoFloor.Track105.trit_odd, 171, 238626567121934858, 17329581092977273651, 2775914655815518801),
  (`RhoFloor.Track105.full_adversary, 383, 17007712083415568935, 15587768068977949152, 12310871455175897440),
  (`RhoFloor.Track105.column_count, 131, 9508708828182958648, 1923979481908756568, 10828642088758303287),
  (`RhoFloor.Track105.low_mono, 182, 11570476003621196319, 4732757687219952264, 313103404970525055),
  (`RhoFloor.Track105.mon_low, 198, 11849075656985100320, 9310374144357523438, 4831523492681503835),
  (`RhoFloor.Track105.multiply_low, 255, 430118107837393748, 11001999103587241720, 5259312097961570691),
  (`RhoFloor.Track105.character_low, 204, 4684100161087397688, 1434018108587263023, 14371980828498393497),
  (`RhoFloor.Track105.large_character, 295, 16162885581527973149, 17406880336449742130, 14872131533403212438),
  (`RhoFloor.Track105.character_spanning, 343, 7458471224342148730, 391849865589431909, 3819427797331131097),
  (`RhoFloor.Track105.rational_agreement, 594, 6204754393552377423, 1123877904439414884, 13477813492135225290),
  (`RhoFloor.Track105.tensor_mean, 222, 3085850969098070282, 3388095030191839284, 12083565123161992600),
  (`RhoFloor.Track105.fair_masks, 297, 15803777604568036258, 12647570571339957390, 733031712054949530),
  (`RhoFloor.Track105.zero_test_degree, 409, 10284881280172652975, 8075995398130616554, 7939721646927857488),
  (`RhoFloor.Track105.xor_union, 338, 15972831282043642389, 6675491768908099140, 16726597560652404532),
  (`RhoFloor.Track105.half_cube, 110, 14831898046475582570, 8943745486053332594, 1751450281594359202),
  (`RhoFloor.Track105.shift_one, 155, 8014716588358388540, 9984137241589663504, 12334477370047138392),
  (`RhoFloor.Track105.block_shift, 223, 13367316732954762821, 302873565232764744, 18339695994378293998),
  (`RhoFloor.Track105.binomial_tail, 181, 16647210965035665370, 18111202692611157857, 10734223392096970979),
  (`RhoFloor.Track105.polynomial_error, 288, 3605796869400245859, 10084830810226544091, 9420415703090249880),
  (`RhoFloor.Track105.tensor_image, 285, 8895292927391732015, 16207676908663689799, 14789638047564022691),
  (`RhoFloor.Track105.squared_bias, 168, 16179457759446176614, 14554598971539361844, 3872400843181826128),
  (`RhoFloor.Track105.biased_slice, 203, 4816827456239153648, 12536930234571301894, 4586963008043743970),
  (`RhoFloor.Track105.tensor_codes, 308, 8675501240675032620, 11034195243354541621, 4499002576654926962),
  (`RhoFloor.Track105.tensor_readout, 411, 10887916873663012223, 2607431824168815881, 1463852241418223062),
  (`RhoFloor.Track105.simultaneous_avoidance, 374, 13070001718980351660, 2997401354031441444, 18193608375002514910),
  (`RhoFloor.Track105.all_flat_degree, 583, 3719467075658296931, 9240399299738044519, 17321279413193946865),
  (`RhoFloor.Track105.matching_example, 131, 16637287006347184698, 8891943856718108496, 3461769921842435923),
  (`RhoFloor.Track105.block_values, 185, 15252850138164636824, 17328586470488333221, 7779714004761773900),
  (`RhoFloor.Track105.six_port, 108, 16090631728794164745, 4015938189056731632, 4028480889864426595),
  (`RhoFloor.Track105.port_weights, 205, 2486395895560014885, 3367660640972534717, 3860623883122348538),
  (`RhoFloor.Track105.complement, 118, 8741039318706783642, 8921840808361318911, 18131558085623826380),
  (`RhoFloor.Track105.links_unique, 167, 16253213939290663246, 7200736353394992565, 11662423007001329959),
  (`RhoFloor.Track105.chain_normalization, 613, 9825684717066666522, 2851304496324417546, 13096228315885715188),
  (`RhoFloor.Track105.expansion_size, 163, 12577665301954645115, 14502716005840574632, 17188175765531150634),
  (`RhoFloor.Track105.cross_elimination, 183, 4282497717019814771, 11141100558924657464, 13259033752197533740),
  (`RhoFloor.Track105.residual_quadratic, 347, 17155749546473677751, 12752524196985175816, 3377009595774170691),
  (`RhoFloor.Track105.eliminate_pair, 633, 4932066180605768048, 9086850230941771861, 2850137705481214070),
  (`RhoFloor.Track105.pair_entry, 217, 7701621213806138856, 5603808991520470278, 15607389640490559830),
  (`RhoFloor.Track105.exceptional_cap, 415, 6778933622871982217, 11660370960121134366, 5145159655918736527),
  (`RhoFloor.Track105.wedge_seeding, 390, 15223758263624662311, 1957685830296749961, 16861337680645212424),
  (`RhoFloor.Track105.wedge_example, 86, 3049060691289141762, 723490445478839829, 1768511308337747788)]

-- The fresh runtime environment lacks printer extensions. Both passes check the
-- pairing above. During elaboration also reproduce the exact text with notation.
private def signatures (render : Bool) : Lean.MetaM Unit := Lean.withOptions
    (fun opts => ((opts.set `pp.maxSteps 500000).set `pp.deepTerms true).set `pp.explicit false) do
  let brief ← IO.FS.readFile "sketches/frontier_tracks/track105_seam21a_exact_643_762_counting_and_highdeg/BRIEF.md"
  let [_, stdout] := brief.splitOn "### Verbatim stdout\n\n```text\n"
    | throwError "Missing signature block"
  let [recorded, _] := stdout.splitOn "\n```"
    | throwError "Missing end of signature record"
  let info ← Lean.getConstInfo `RhoFloor.Track105.track105_master_capstone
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
  unless count == 188 && count == typePins.size && remaining.isEmpty do throwError "Incomplete signature comparison"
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

private def cap := `RhoFloor.Track105.track105_master_capstone
private def umbrella := `RhoFloor.Frontier.Track105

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
  (`RhoFloor.Frontier.Track105, #[1,0,1,1,0,1,0]),
  (`RhoFloor.Frontier.Track105Adaptive, #[13,5,18,10,0,11,5]),
  (`RhoFloor.Frontier.Track105Assembly, #[6,2,8,6,0,6,2]),
  (`RhoFloor.Frontier.Track105Bank, #[7,5,12,7,0,7,5]),
  (`RhoFloor.Frontier.Track105Batches, #[12,7,19,10,0,11,7]),
  (`RhoFloor.Frontier.Track105Branch, #[13,3,16,8,0,10,3]),
  (`RhoFloor.Frontier.Track105Certificates, #[18,10,28,13,0,15,10]),
  (`RhoFloor.Frontier.Track105Degree, #[16,3,19,10,0,13,3]),
  (`RhoFloor.Frontier.Track105Dual, #[33,17,50,15,0,24,17]),
  (`RhoFloor.Frontier.Track105Enumeration, #[10,10,20,8,0,9,10]),
  (`RhoFloor.Frontier.Track105Fourier, #[7,4,11,7,0,7,4]),
  (`RhoFloor.Frontier.Track105Growth, #[14,11,25,10,0,11,11]),
  (`RhoFloor.Frontier.Track105Potential, #[11,2,13,7,1,10,2]),
  (`RhoFloor.Frontier.Track105Prediction, #[5,2,7,5,0,5,2]),
  (`RhoFloor.Frontier.Track105Readout, #[8,6,14,8,0,8,6]),
  (`RhoFloor.Frontier.Track105Reduction, #[13,5,18,10,0,11,5]),
  (`RhoFloor.Frontier.Track105Slices, #[22,6,28,15,0,18,6]),
  (`RhoFloor.Frontier.Track105Spanning, #[14,4,18,8,0,10,4]),
  (`RhoFloor.Frontier.Track105Systems, #[4,0,4,4,0,4,0]),
  (`RhoFloor.Frontier.Track105Tail, #[5,15,20,5,0,5,15]),
  (`RhoFloor.Frontier.Track105Tensor, #[8,3,11,8,0,8,3]),
  (`RhoFloor.Frontier.Track105Terminal, #[15,10,25,10,0,12,10]),
  (`RhoFloor.Frontier.Track105Wedge, #[11,10,21,4,2,10,10])]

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
  unless roots.size == 406 && distinctNames.size == 406 do throwError "Kernel inventory changed"
  unless capSeen && expected.size == 188 do throwError "Unexpected component count"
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
    if entry.fileName.startsWith "Track105" && entry.fileName.endsWith ".lean" then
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
