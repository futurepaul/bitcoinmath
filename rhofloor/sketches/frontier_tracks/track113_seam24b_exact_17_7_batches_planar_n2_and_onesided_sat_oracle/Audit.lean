import Lean
import RhoFloor.Frontier.Track113

-- Dependency traversal and final parser check adapted from Tracks 103, 108 and 111.
open Lean Meta Elab Command

run_cmd do
  if (← getFileMap).source.contains ("#ex" ++ "it") then
    throwError "Unexpected early exit"

private def umbrella := `RhoFloor.Frontier.Track113
private def cap := `RhoFloor.Track113.track113_master_capstone

private def inventory : Array (Name × Nat × Nat × UInt64) := #[
  (`RhoFloor.Frontier.Track113, 1, 0, 7959250372363323378),
  (`RhoFloor.Frontier.Track113Cycle, 60, 34, 7831168441215712705),
  (`RhoFloor.Frontier.Track113Tables, 44, 11, 12372074213413036686),
  (`RhoFloor.Frontier.Track113Ranks, 83, 54, 9186878094850206554),
  (`RhoFloor.Frontier.Track113Slices, 33, 7, 7101699176764300838),
  (`RhoFloor.Frontier.Track113Arms, 23, 3, 9952305729226239113),
  (`RhoFloor.Frontier.Track113Batch, 111, 74, 15541681142548875209),
  (`RhoFloor.Frontier.Track113Width, 20, 5, 496361413625548881),
  (`RhoFloor.Frontier.Track113Five, 48, 13, 17859027996891995579),
  (`RhoFloor.Frontier.Track113Moments, 24, 11, 4821415652161153666),
  (`RhoFloor.Frontier.Track113Thinning, 11, 4, 11373267779345780208),
  (`RhoFloor.Frontier.Track113Laws, 34, 10, 9524307901831026767),
  (`RhoFloor.Frontier.Track113Adaptive, 26, 3, 3690585522030297622),
  (`RhoFloor.Frontier.Track113Fidelity, 17, 3, 11543147496482349972),
  (`RhoFloor.Frontier.Track113Mixtures, 6, 1, 1828967041975108896),
  (`RhoFloor.Frontier.Track113Planar, 33, 15, 16263899048399385822),
  (`RhoFloor.Frontier.Track113Boxes, 64, 13, 14480269205790854342),
  (`RhoFloor.Frontier.Track113Rational, 22, 7, 16061301160920852618),
  (`RhoFloor.Frontier.Track113Differences, 12, 5, 17573069601332121396),
  (`RhoFloor.Frontier.Track113Census, 43, 15, 6001879387658523750),
  (`RhoFloor.Frontier.Track113Paths, 27, 3, 18200192142252057190),
  (`RhoFloor.Frontier.Track113Oracle, 97, 14, 14551944538522575542),
  (`RhoFloor.Frontier.Track113Suppression, 33, 6, 5151441164353699520)]

private def pins : Array (Name × UInt64 × UInt64 × UInt64) := #[
  (`RhoFloor.Track113.full_bit, 11111692837482804666, 2461002030678191325, 2012239096),
  (`RhoFloor.Track113.stripe_bit, 7285928241704695747, 11310454096371425351, 1081610204),
  (`RhoFloor.Track113.pack, 1947338478841045712, 3090897165681194532, 2223081264),
  (`RhoFloor.Track113.cycle_check, 433173804118888990, 6503189599424225551, 2546051814),
  (`RhoFloor.Track113.forbidden_cycle, 18072522370899197916, 13413404379333399459, 1963321247),
  (`RhoFloor.Track113.forbidden_punctured, 12018744150945186825, 9572542878768975426, 2030588579),
  (`RhoFloor.Track113.signed_witness, 14627050969728362753, 374256800206664811, 2339322112),
  (`RhoFloor.Track113.positive_witness, 16388697644067116019, 9674254286814154902, 1778742273),
  (`RhoFloor.Track113.tensor_witness, 1529137631130729158, 2637169619297205380, 289925427),
  (`RhoFloor.Track113.support_of_cycle, 14812187626341058161, 18107996262967753793, 1794411538),
  (`RhoFloor.Track113.cycle_rotation, 6012214151652155675, 2113994851575098607, 1558667164),
  (`RhoFloor.Track113.cycle_reversal, 17876601961177656088, 2264201615889757868, 3114220971),
  (`RhoFloor.Track113.all_orders, 7789625076454644679, 11123735180948339068, 2986722502),
  (`RhoFloor.Track113.no_positive_cycle, 4438369066695134354, 10964404994340637959, 1056802021),
  (`RhoFloor.Track113.promised_witness, 2027823437240270966, 6324965702659182158, 3289092762),
  (`RhoFloor.Track113.batch_g, 9960417402511529851, 388499417347639859, 3478954993),
  (`RhoFloor.Track113.single_entries, 11601944501146126144, 17312634040237588873, 2127674055),
  (`RhoFloor.Track113.pair_entries, 4820921837402402699, 14357948712349110591, 35206365),
  (`RhoFloor.Track113.single_det, 9591664708325513308, 4193439405204875232, 227902577),
  (`RhoFloor.Track113.first_det, 9589937128608535566, 3465301063413900113, 2882122928),
  (`RhoFloor.Track113.small_det, 8556348695832397399, 7802051229412009304, 3663104086),
  (`RhoFloor.Track113.pair_ranks, 12831098579938165588, 17011167330160056416, 572212928),
  (`RhoFloor.Track113.mixed_ranks, 14343863457908489933, 5168130760446395108, 173896362),
  (`RhoFloor.Track113.cut_rank, 16087301003909885256, 12733379090070658167, 2905841346),
  (`RhoFloor.Track113.bridge_exclusion, 10227014479068175448, 5470081300500497256, 1488941229),
  (`RhoFloor.Track113.mixed_exclusion, 18404996574754159561, 6316727964502029827, 865174467),
  (`RhoFloor.Track113.ordered_pairs, 1643424768011617145, 6044221713858452313, 1243810821),
  (`RhoFloor.Track113.single_identities, 3566622733940603884, 2705812959220722685, 1659340649),
  (`RhoFloor.Track113.read_certificate, 13633952623997320242, 18353226225227379192, 201671872),
  (`RhoFloor.Track113.finite_triples, 15074087026771600774, 919094981932006347, 3497052456),
  (`RhoFloor.Track113.finite_slices, 16311253250428440599, 17197171050953028943, 2625589148),
  (`RhoFloor.Track113.two_copy_five, 4163165480060196600, 5733112624239827957, 2074874290),
  (`RhoFloor.Track113.fooling_bound, 8404797756168561514, 14629690157636625213, 3088270544),
  (`RhoFloor.Track113.no_two_wire_slice, 6627580687384305186, 17278637453741589504, 2474210805),
  (`RhoFloor.Track113.return_counterexample, 6788190700311002319, 2382343372287380053, 3724452470),
  (`RhoFloor.Track113.triple_cost, 17411428966107460623, 4566043525207837436, 265746536),
  (`RhoFloor.Track113.distinct_pair_cost, 6052119614257178697, 13738099401703530636, 2178364588),
  (`RhoFloor.Track113.no_return, 4520095818011524241, 10232741784203280111, 882200562),
  (`RhoFloor.Track113.empty_column, 12074102079300140550, 7668418669250255400, 2466030176),
  (`RhoFloor.Track113.single_near, 7551954829442463903, 1554292189260234527, 4036038261),
  (`RhoFloor.Track113.eliminate_relay, 7050666469596411349, 17191559170848961629, 2261957146),
  (`RhoFloor.Track113.forced_permutation, 16527062834160536937, 4884169400697497673, 1273904526),
  (`RhoFloor.Track113.arm_permutations, 6185663257819716016, 5908328443964951993, 1430758287),
  (`RhoFloor.Track113.mixed_arm, 12306882826903153051, 7082445669172122989, 94402379),
  (`RhoFloor.Track113.identity_product, 7716346788792791644, 17539637197141393264, 1589610075),
  (`RhoFloor.Track113.mixed_cost, 9904263059489290348, 15202354083192230344, 3288890875),
  (`RhoFloor.Track113.local_obstructions, 9546520631718242605, 16907234956395428226, 261838828),
  (`RhoFloor.Track113.five_colors, 14821978133507318602, 3403936693723190223, 2871840140),
  (`RhoFloor.Track113.center_limit, 6308239307662041235, 14058471999159560067, 296310777),
  (`RhoFloor.Track113.center_account, 10269353106248998823, 5929373118620757463, 1148029196),
  (`RhoFloor.Track113.sharp_incidence, 17622901097009810579, 16315797302765993045, 3212785821),
  (`RhoFloor.Track113.connected_floor, 9027383202272373970, 14946270426110479819, 4082654467),
  (`RhoFloor.Track113.coarsen, 699043133715045607, 5641862945235046871, 2852506483),
  (`RhoFloor.Track113.leg_limit, 10552259785948528360, 13130878703754561949, 3248281025),
  (`RhoFloor.Track113.reduce_diagram, 10661877405316115879, 1595192656655082360, 2714283552),
  (`RhoFloor.Track113.batch_minimum, 1971407158341883941, 1983944793126004375, 1691065408),
  (`RhoFloor.Track113.exact_direct_sums, 6107815772953006904, 13718581654210895361, 50732790),
  (`RhoFloor.Track113.tile_diagram, 7337933007099746414, 10992461670444936576, 169255449),
  (`RhoFloor.Track113.tiled_witnesses, 3123084404398217772, 12956664567372226958, 1277460853),
  (`RhoFloor.Track113.diagram_minima, 8732566646879985998, 8949479675728463532, 689775602),
  (`RhoFloor.Track113.trace_count, 12069773233180407345, 9631491739365430457, 2651992523),
  (`RhoFloor.Track113.gate_cost, 3611212407137095830, 1616394517100316301, 1956235321),
  (`RhoFloor.Track113.terminal_rank, 8758116886039637806, 8895955240251891501, 4132061616),
  (`RhoFloor.Track113.integer_cramer, 15227084964137911430, 12383120642902539350, 926313155),
  (`RhoFloor.Track113.boolean_minor, 17513341465440066667, 2979109671514194783, 2217982213),
  (`RhoFloor.Track113.minor_bits, 18269417437506703536, 16170767340507033166, 2733482968),
  (`RhoFloor.Track113.recover_column, 2289952633484125906, 5993664851459077419, 3441674811),
  (`RhoFloor.Track113.bilinear_update, 12423450669497643710, 14915136581910332931, 947206843),
  (`RhoFloor.Track113.total_width, 10772013615339864981, 10658323565457135971, 2529481235),
  (`RhoFloor.Track113.undirected_swap, 17498612311215682210, 14294519037756814664, 3135873172),
  (`RhoFloor.Track113.planarize, 9404494147473053154, 3213700435060607079, 1945002358),
  (`RhoFloor.Track113.planar_barrier, 15013943492262727195, 5203780532462211719, 68099162),
  (`RhoFloor.Track113.exhaustive_flip, 6497986561028731890, 4095956036517496764, 1382987991),
  (`RhoFloor.Track113.five_maps, 12686098756134004938, 12474305869170608634, 1549690341),
  (`RhoFloor.Track113.no_single_flip, 10418386744841749326, 17691604904265396686, 2783172926),
  (`RhoFloor.Track113.singleton_function, 5435067973580369412, 7398085441929733113, 2177346414),
  (`RhoFloor.Track113.joint_cycle_obstruction, 2762406724776443678, 14108294646556876545, 1554410846),
  (`RhoFloor.Track113.conditional_independence_five, 2483176957360369274, 10337946882435313535, 932884988),
  (`RhoFloor.Track113.tilted_coin, 584221670374150092, 16202040870152732118, 759450140),
  (`RhoFloor.Track113.product_mgf, 11003290261381026551, 9376791042942582394, 4121443193),
  (`RhoFloor.Track113.moment_match, 8112163470951574490, 17299164676246006848, 2796219741),
  (`RhoFloor.Track113.even_moment, 7043870315467242392, 4482627474494411643, 1320906229),
  (`RhoFloor.Track113.thinning_tail, 6285751702048413688, 4260908556904176418, 1956125124),
  (`RhoFloor.Track113.one_seed, 14339480250330414260, 12265135778772701099, 3410564104),
  (`RhoFloor.Track113.linear_ambiguity, 1913026411253957263, 5606358803029859712, 2547447621),
  (`RhoFloor.Track113.polynomial_seed, 13554883178370018726, 3411221988558979202, 1260372461),
  (`RhoFloor.Track113.single_selection_example, 7776235389714274641, 4099621964063186821, 584499334),
  (`RhoFloor.Track113.cut_independence, 11555859973600369440, 3212343999385609843, 2307966464),
  (`RhoFloor.Track113.joint_components, 13523763386819467578, 17294756502619459915, 2368836118),
  (`RhoFloor.Track113.three_bit_counterexample, 6656708190531498154, 3491452338033453027, 3883507225),
  (`RhoFloor.Track113.relative_entropy, 10910617780468163867, 14267907067265749793, 3382848302),
  (`RhoFloor.Track113.log_sum, 1745279177463891022, 2517688203710634954, 397320104),
  (`RhoFloor.Track113.kl_processing, 12601206850408285392, 15694743468264665521, 1954351999),
  (`RhoFloor.Track113.atom_bill, 3625193892699389835, 17091447763218157812, 1113562623),
  (`RhoFloor.Track113.entropy_nonneg, 13796457862142052930, 9582161787830915097, 2358697436),
  (`RhoFloor.Track113.entropy_max, 2640247804243912846, 1650938077273533083, 1923895134),
  (`RhoFloor.Track113.info_bound, 4882237376193541463, 10150153201876181286, 3003183908),
  (`RhoFloor.Track113.info_processing, 1201076955999701010, 11292807364820906809, 2809218183),
  (`RhoFloor.Track113.cut_information, 8358750264102956419, 18261858107442529575, 4228207224),
  (`RhoFloor.Track113.wire_entropy, 17454515126174245095, 11785156349224712054, 3196297563),
  (`RhoFloor.Track113.pivot, 14817513841321611927, 12700557854351751687, 1276904145),
  (`RhoFloor.Track113.binary_deficit, 12049101124517870223, 13856205327476165408, 3181663345),
  (`RhoFloor.Track113.event_kl, 2907428634893853747, 17198842528456705488, 641310725),
  (`RhoFloor.Track113.adaptive_event, 1751907176846600016, 18240829566091717606, 2739608949),
  (`RhoFloor.Track113.bias_cost, 1654664926833175664, 6652207268040237033, 1200770288),
  (`RhoFloor.Track113.splice_zeros, 4878733149115229839, 8522268101124175391, 3698424726),
  (`RhoFloor.Track113.disjoint_charge, 18035169377475248000, 8255424181245304790, 2118682655),
  (`RhoFloor.Track113.equation_nine, 5009715912883910029, 15443768484597276192, 1830853375),
  (`RhoFloor.Track113.swap_group, 4896314480820850687, 3608546692371298712, 3244515573),
  (`RhoFloor.Track113.three_groups, 7183611329728250320, 4497726536323605595, 998146558),
  (`RhoFloor.Track113.robust_margin, 11868001138429393036, 17782329614431485381, 207884288),
  (`RhoFloor.Track113.information_floor, 10998630600907541885, 3621239971057599628, 2516487781),
  (`RhoFloor.Track113.adaptive_linear, 14585125776812845580, 17441583656989975737, 90095249),
  (`RhoFloor.Track113.splice_support, 16466196752741935416, 15501182883277158060, 947590688),
  (`RhoFloor.Track113.conditional_swap, 4890227732709422200, 13589264852975114131, 3396428822),
  (`RhoFloor.Track113.pivot_pair, 7903096271354480737, 17115262690177317963, 196741411),
  (`RhoFloor.Track113.robust_charge, 13884260744435553119, 14290816601545485667, 3901003370),
  (`RhoFloor.Track113.average_step, 10271865222955011034, 9219370851617742334, 237394999),
  (`RhoFloor.Track113.mean_add, 14874156229388970216, 18207500054957887981, 546033177),
  (`RhoFloor.Track113.mean_scale, 16878534866699042498, 10961692929229510336, 3784236897),
  (`RhoFloor.Track113.mean_step, 3158942310191337929, 17973586631821574472, 513077002),
  (`RhoFloor.Track113.mean_le, 12982136334200712714, 14191594166960328416, 1120888193),
  (`RhoFloor.Track113.two_readers, 3844413736345880825, 17458152543489822776, 1251829230),
  (`RhoFloor.Track113.read_twice, 13678188053592251467, 12720649686302399457, 2957856031),
  (`RhoFloor.Track113.split_fidelity, 17414624279916090315, 17255533643546061889, 1267418110),
  (`RhoFloor.Track113.overlap, 10037374965071253550, 8022767979409455862, 2555254981),
  (`RhoFloor.Track113.robust_separator, 1861475625357560081, 3314651031765599039, 2585693581),
  (`RhoFloor.Track113.zigzag_size, 13894557679838413083, 17325262901945829220, 4245376731),
  (`RhoFloor.Track113.zigzag_induction, 60926367477306196, 13537194467547014254, 1426402056),
  (`RhoFloor.Track113.two_banks, 684517401884238188, 16204530792986499158, 1707979848),
  (`RhoFloor.Track113.partition_mass, 13217420948850474578, 9044790598834832743, 2177777425),
  (`RhoFloor.Track113.greedy_tail, 16221646247142303241, 3403809612130429500, 4061384734),
  (`RhoFloor.Track113.hit_formula, 12269872186891184121, 3504205414510888361, 2643222266),
  (`RhoFloor.Track113.disk_series, 18145851692790827120, 13722596233768518470, 2523310065),
  (`RhoFloor.Track113.selector_tree, 14479501742641072241, 14534525520038865089, 2834777611),
  (`RhoFloor.Track113.surface_paths, 3584504475095897399, 7191863431079363950, 3216081302),
  (`RhoFloor.Track113.genus_separator, 16843524381730472043, 15720820487822140393, 488579099),
  (`RhoFloor.Track113.recursive_separator, 14163697605663937626, 5082928519399519139, 3070460532),
  (`RhoFloor.Track113.genus_floor, 2011560030694873807, 869144406465865873, 3743305773),
  (`RhoFloor.Track113.planar_rates, 4831896806624595575, 2087131176114983917, 789161081),
  (`RhoFloor.Track113.tied_loss, 14921473541899780358, 17894030007110818186, 770448426),
  (`RhoFloor.Track113.dense_piece, 18043111503494153371, 6382897082617209972, 4194150629),
  (`RhoFloor.Track113.distance_projection, 4819777150711415864, 6212949504883682441, 76667439),
  (`RhoFloor.Track113.code_fidelity, 3494954805762812365, 8399674048754608822, 1413433766),
  (`RhoFloor.Track113.golden_root, 1015176394925023808, 8104442119632619774, 3760208652),
  (`RhoFloor.Track113.unique_golden, 1372901986461201585, 10493792872420227852, 4049087384),
  (`RhoFloor.Track113.active_constant, 12320195885312958281, 15972337155413123210, 4082097036),
  (`RhoFloor.Track113.fixed_support, 5299855398187318526, 6231736107655066332, 942945412),
  (`RhoFloor.Track113.golden_layout, 7811215262323950955, 10253124881935467481, 568618355),
  (`RhoFloor.Track113.irrational_local, 4008722249258819695, 11620759847501168660, 1302452103),
  (`RhoFloor.Track113.link_path, 5089062385523759120, 10925684853062714208, 4219455578),
  (`RhoFloor.Track113.pin_half, 11048835731850860371, 14704008728203026593, 3245706025),
  (`RhoFloor.Track113.ladder_step, 6781164911113645967, 14552611044421977753, 1491639848),
  (`RhoFloor.Track113.ladder_cost, 6452587148778861663, 1667595699022395412, 1801097864),
  (`RhoFloor.Track113.squaring_ladder, 17315471966028386904, 11669479739875913525, 4265608613),
  (`RhoFloor.Track113.forced_denominator, 10251929924854821445, 11201666803749789311, 1480894043),
  (`RhoFloor.Track113.eisenstein_two, 9218858593578855511, 9991820347001745355, 2473013714),
  (`RhoFloor.Track113.joint_degree, 3630360611578823654, 9448115753931884869, 3315813865),
  (`RhoFloor.Track113.all_cells, 17909388211115926837, 17074522894422111411, 843303196),
  (`RhoFloor.Track113.union_table_iff, 3552136559658594020, 3948511945518070617, 1269834108),
  (`RhoFloor.Track113.union_forces_root, 16943418675208456311, 18124032488525490072, 1827709433),
  (`RhoFloor.Track113.all_golden_cells, 11295008055948129541, 15045202203303516197, 1438428756),
  (`RhoFloor.Track113.linked_value, 9405958358660372455, 2571334198182166837, 1442661481),
  (`RhoFloor.Track113.ladder_equations, 13226281498096794142, 11647706933847449803, 1053094969),
  (`RhoFloor.Track113.linked_degree, 4463429093539284351, 143893148999499039, 2231414843),
  (`RhoFloor.Track113.linked_denominator, 3519371856927669355, 15247258884735686269, 2743308775),
  (`RhoFloor.Track113.disable_zeros, 5886136879105460670, 8983193660624256000, 1119722549),
  (`RhoFloor.Track113.minimum_point, 7504163655955383753, 4232794391432063600, 2200887786),
  (`RhoFloor.Track113.active_step, 9360133788347563707, 13674151987210220901, 88388815),
  (`RhoFloor.Track113.gram_projection, 984064488396723328, 17993418961138558554, 546927644),
  (`RhoFloor.Track113.gram_functional, 15510296020268991763, 4645345187549279160, 105795256),
  (`RhoFloor.Track113.solve_types, 1696067646962069598, 8298666676381779872, 3812407340),
  (`RhoFloor.Track113.functional_sum, 7455328457332205125, 5510327270026561117, 1261452393),
  (`RhoFloor.Track113.polynomial_bits, 9865450339776845659, 15731094698654484552, 2928843126),
  (`RhoFloor.Track113.lattice_index, 2759487844295515133, 1839336466432502331, 1318249501),
  (`RhoFloor.Track113.triangular_pivot, 13597925961213208665, 2602170103742671053, 1350045874),
  (`RhoFloor.Track113.triangular_coordinates, 14982969084438742951, 7647528559316372961, 3282794566),
  (`RhoFloor.Track113.character_lift, 4587184040340804253, 805572010161294524, 1990872128),
  (`RhoFloor.Track113.independent_products, 17740592536174910921, 12104999932416180845, 3851996247),
  (`RhoFloor.Track113.choose_gap, 11210464969879679227, 9229539277717988204, 2727465248),
  (`RhoFloor.Track113.gap_bits, 13310507161663612572, 17440685922776319406, 80884015),
  (`RhoFloor.Track113.smart_promise, 8902593107287965835, 17838354643729686316, 3026527240),
  (`RhoFloor.Track113.few_to_gap, 7981379516543084032, 10012421046432259881, 869811016),
  (`RhoFloor.Track113.rational_row, 4663179605221751309, 13737601080729324468, 2143899897),
  (`RhoFloor.Track113.certified_iff, 14625133334050930399, 6491407186820662254, 461401654),
  (`RhoFloor.Track113.census_size, 14346539325534398839, 4551837480224679749, 2360064803),
  (`RhoFloor.Track113.threshold_sum, 9001229944056776127, 17335419835286853935, 2544111150),
  (`RhoFloor.Track113.exact_census, 2293738747156068515, 8321322565513580575, 1088326740),
  (`RhoFloor.Track113.census_round, 15266765980489886274, 4569189478243395844, 1143303143),
  (`RhoFloor.Track113.few_parallel, 15859283132847204284, 11206759301539715796, 1336052052),
  (`RhoFloor.Track113.ph_gap, 3911832807857184270, 12334332679207511340, 968030215),
  (`RhoFloor.Track113.ph_cost, 5663454375856106879, 2396575641132772638, 3294423669),
  (`RhoFloor.Track113.uniform_third, 6009013213338830566, 15856674955960113741, 4028661378),
  (`RhoFloor.Track113.path_form, 16096676156663397621, 4875990320719555967, 246739205),
  (`RhoFloor.Track113.path_compile, 1768759601477244628, 16515118980887877847, 2369421929),
  (`RhoFloor.Track113.clear_denominators, 12576557511947507633, 497712332652685327, 3670355545),
  (`RhoFloor.Track113.exact_chain, 8989074920077275886, 15824088757751659477, 3857010241),
  (`RhoFloor.Track113.linear_poly, 4025119868291349127, 12472670197680956388, 3959427488),
  (`RhoFloor.Track113.sat_membership, 2765241992014331737, 12423906691385796746, 2724101802),
  (`RhoFloor.Track113.sampler_to_census, 17853429188750871112, 304702051209904554, 3354180473),
  (`RhoFloor.Track113.sat_parallel, 3050086019760700549, 12795659909793125664, 3635307753),
  (`RhoFloor.Track113.length_order, 15530876026328439143, 13355352108442347448, 1480152461),
  (`RhoFloor.Track113.code_stable, 2362528878505116383, 1123265963314336053, 876420955),
  (`RhoFloor.Track113.code_answer, 8610475296728719316, 3122528105919599682, 3695979662),
  (`RhoFloor.Track113.unique_address, 5836478089155199506, 1857276999197933398, 3870796456),
  (`RhoFloor.Track113.inactive_fiber, 3199060614901531199, 2501234927326578095, 4063596202),
  (`RhoFloor.Track113.expansion_budget, 13404633060022279533, 6209267447022257883, 1692963742),
  (`RhoFloor.Track113.abort_sound, 3495740712540570156, 5638692652697679750, 1136460306),
  (`RhoFloor.Track113.selected_complete, 14014246583721654968, 1397685176705640357, 2502273603),
  (`RhoFloor.Track113.abort_example, 15203960905527285523, 12952417355586440026, 1541003393),
  (`RhoFloor.Track113.coincidence_bound, 15287528126335368472, 2009592116826950731, 2475183310),
  (`RhoFloor.Track113.coincidence_decay, 14111710201337082700, 18223169392489340159, 2019539803),
  (`RhoFloor.Track113.uniform_matches, 7603302573535679470, 17161775899317009173, 3358548750),
  (`RhoFloor.Track113.first_exposure, 10756557152844670171, 6653303854627825159, 858866426),
  (`RhoFloor.Track113.row_risk, 19161890019631596, 13022036645276076913, 3456967262),
  (`RhoFloor.Track113.suppression_chance, 10906487703169075807, 1768630650347488543, 1275159212),
  (`RhoFloor.Track113.half_selections, 11608516943914049285, 13320077030451802951, 3755770949),
  (`RhoFloor.Track113.row_decay, 9612752388523073140, 17315868833832726929, 3437805804),
  (`RhoFloor.Track113.row_moment, 1035549964493574576, 12714912180039898905, 1200055165),
  (`RhoFloor.Track113.restricted_tail, 14962843751387524849, 14925467559390144121, 1087727784),
  (`RhoFloor.Track113.global_suppression, 1153496950327744135, 3860483811301335678, 792581670),
  (`RhoFloor.Track113.enumeration_tail, 5480712030197699957, 16299616794991165475, 3637584555),
  (`RhoFloor.Track113.two_exposures, 3704610165930558109, 2722542581647659128, 1388258236),
  (`RhoFloor.Track113.avoid_other_rows, 4926581825932833639, 10814837496478778961, 2482362085),
  (`RhoFloor.Track113.exponential_room, 14170029492888629875, 18048381207620976351, 3025834066),
  (`RhoFloor.Track113.selection_room, 17120423536971363676, 10899041335265131279, 2140993805),
  (`RhoFloor.Track113.suppression_transfer, 2443063679809088252, 1614408740341928857, 419208962),
  (`RhoFloor.Track113.exposure_bounds, 16380280033763391060, 1065027596939108195, 1317323821),
  (`RhoFloor.Track113.simultaneous_failure, 12728459200595788684, 5379307019491254196, 2649684127),
  (`RhoFloor.Track113.oracle_separation, 10972293663326115866, 2118627725679730795, 3190470829)]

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
  unless hash ci.type == 4200431044 && hash body == 1451085398 do throwError "Master changed"
  let doc ← IO.FS.readFile "sketches/frontier_tracks/track113_seam24b_exact_17_7_batches_planar_n2_and_onesided_sat_oracle/TRACK113_BRIEF.md"
  let [_, tail] := doc.splitOn "## Ordered signatures\n\n```text\n" | throwError "Missing signatures"
  let [block, _] := tail.splitOn "\n```" | throwError "Signature terminator"
  let lines := (block.splitOn "\n").toArray
  unless lines.size == pins.size && source.size == pins.size && pins.size == 230 do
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
      | _ => throwError "Unrecognized library declaration {n}"
      let .thmInfo _ := ci | continue
      if !isPrivateName n && (Lean.declRangeExt.find? env n).isSome && n != cap then
        if source.contains n then throwError "Duplicate {n}"
        source := source.insert n
    roots := roots ++ data.constNames
  for m in env.header.moduleNames do
    if m.toString.startsWith umbrella.toString && !mods.contains m then throwError "Extra module {m}"
  for (n,_) in env.checked.get.constants do
    if (`RhoFloor.Track113).isPrefixOf (privateToUserName n) && !names.contains n then
      throwError "Outside inventory {n}"
  for (n,ci) in env.checked.get.constants.map₂.toList do
    match ci with
    | .defnInfo _ | .thmInfo _ | .inductInfo _ | .ctorInfo _ | .recInfo _ | .quotInfo _ => pure ()
    | _ => throwError "Unexpected local declaration {n}"
  unless roots.size == 872 && names.size == 872 && names.contains cap do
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
  unless hash (String.Pos.Raw.extract source 0 pos) == 3398052978912709046 do
    throwError "Audit preamble changed"
