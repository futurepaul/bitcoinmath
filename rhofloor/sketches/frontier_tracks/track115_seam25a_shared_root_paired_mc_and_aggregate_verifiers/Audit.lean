import Lean
import RhoFloor.Frontier.Track115

-- Dependency traversal and final parser check adapted from Track 114.
open Lean Meta Elab Command

run_cmd do
  if (← getFileMap).source.contains ("#ex" ++ "it") then
    throwError "Unexpected early exit"

private def umbrella := `RhoFloor.Frontier.Track115
private def cap := `RhoFloor.Track115.track115_master_capstone

private def inventory : Array (Name × Nat × Nat × UInt64) := #[
  (`RhoFloor.Frontier.Track115, 1, 0, 10084291915433310633),
  (`RhoFloor.Frontier.Track115Aggregate, 6, 1, 1779553077137366746),
  (`RhoFloor.Frontier.Track115Bypass, 45, 16, 7890196270698660132),
  (`RhoFloor.Frontier.Track115Cells, 14, 6, 17929294589726073337),
  (`RhoFloor.Frontier.Track115Collapse, 20, 7, 16334264038950991825),
  (`RhoFloor.Frontier.Track115Correction, 10, 2, 16759522553550875739),
  (`RhoFloor.Frontier.Track115Determinant, 26, 15, 2696794631866862746),
  (`RhoFloor.Frontier.Track115Dispatch, 10, 0, 6119410936131823225),
  (`RhoFloor.Frontier.Track115Execution, 11, 2, 10917537259222871524),
  (`RhoFloor.Frontier.Track115Extension, 11, 5, 8306732488489056756),
  (`RhoFloor.Frontier.Track115Forest, 28, 11, 16664911043212432601),
  (`RhoFloor.Frontier.Track115Hierarchy, 11, 4, 15754209857476991012),
  (`RhoFloor.Frontier.Track115Influence, 16, 8, 10409060948489444985),
  (`RhoFloor.Frontier.Track115Local, 13, 6, 7690972990301836893),
  (`RhoFloor.Frontier.Track115Majority, 30, 10, 4584744630661639617),
  (`RhoFloor.Frontier.Track115Masks, 14, 2, 1459003169997869129),
  (`RhoFloor.Frontier.Track115Oracle, 16, 4, 6619970662357768338),
  (`RhoFloor.Frontier.Track115Partition, 33, 5, 16085078712572466469),
  (`RhoFloor.Frontier.Track115Potential, 25, 1, 13555210301966194261),
  (`RhoFloor.Frontier.Track115Powers, 35, 7, 9736371049410362825),
  (`RhoFloor.Frontier.Track115Rectangles, 65, 6, 13302915354152011309),
  (`RhoFloor.Frontier.Track115Sampling, 21, 4, 11942075758541367617),
  (`RhoFloor.Frontier.Track115Structural, 16, 9, 6844796633143421120),
  (`RhoFloor.Frontier.Track115Transfer, 11, 2, 11836878209512771661)]

-- Rendered signature, kernel type and proof.
private def pins : Array (Name × UInt64 × UInt64 × UInt64) := #[
  (`RhoFloor.Track114.inverse_pair, 9823423062193729685, 16140119680372863424, 3910514565),
  (`RhoFloor.Track114.plane_criterion, 17153239437429795487, 14207798813365699211, 3652057141),
  (`RhoFloor.Track114.cubic_kernel, 13061585950364383204, 6629975028748004518, 2670525466),
  (`RhoFloor.Track114.six_bases, 10114712965253717912, 5714095522240120889, 3175315979),
  (`RhoFloor.Track114.wedge_count, 4764828269716505056, 578169069371566669, 3913871847),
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
  (`RhoFloor.Track114.live_raw, 17705094695742127733, 9424071619420840260, 1835449263),
  (`RhoFloor.Track114.live_sub, 11592659525610147907, 8128907787630512262, 3188944415),
  (`RhoFloor.Track114.both_affine, 2252478110913535118, 3834039695822466742, 1975763523),
  (`RhoFloor.Track114.live_sum, 5727711321466456109, 4631157957689556305, 3293266301),
  (`RhoFloor.Track114.live_product, 817544178853864261, 15020114679232625346, 3813340616),
  (`RhoFloor.Track114.avg_surj, 15896681927313860764, 10734688892482383222, 984549950),
  (`RhoFloor.Track114.row_space, 6824348793182758692, 17714904784036993911, 2023397683),
  (`RhoFloor.Track114.asymmetric, 11972564725944192236, 196520387163246870, 3943446533),
  (`RhoFloor.Track114.skew_cost, 9172739165938024941, 17806522179694102098, 216876762),
  (`RhoFloor.Track114.unique_coefficients, 9307822164774015226, 12099861931890241830, 2013120929),
  (`RhoFloor.Track114.affine_tests, 13226231879299951811, 11429517786461678313, 52947587),
  (`RhoFloor.Track114.guess_phase, 6677306710309124767, 11195832915158340179, 970663777),
  (`RhoFloor.Track114.skip_free, 1102094199365657605, 10944694169437241046, 2323790964),
  (`RhoFloor.Track114.formal_fiber, 18107859880465364361, 13689767533822348543, 2649615998),
  (`RhoFloor.Track114.history_dimension, 3052003486786528392, 9383640343056627244, 2288044064),
  (`RhoFloor.Track114.substitute_rows, 1380762723360524319, 1260981987683766433, 2973205035),
  (`RhoFloor.Track114.span_representation, 15612590874902166273, 4790303695612212128, 2434845952),
  (`RhoFloor.Track114.later_cancellation, 6802560901124732344, 16491141351467560965, 1656487797),
  (`RhoFloor.Track114.inactive_substitution, 16420110033870604747, 12417537507255940417, 968445177),
  (`RhoFloor.Track114.raw_reduction, 14783996859535284923, 12662171797599984150, 212631905),
  (`RhoFloor.Track114.character_fold, 10987465267116022616, 5242846527652485562, 435451806),
  (`RhoFloor.Track114.interpolate_sums, 10844324860524446063, 1132757017290199012, 3008306188),
  (`RhoFloor.Track114.independent_moment, 8082978336500026922, 12305225048012043514, 4024600094),
  (`RhoFloor.Track114.graph_table, 17687182261480660867, 2339619675665298523, 3491609398),
  (`RhoFloor.Track114.all_images, 16868054908402753193, 11702297060709009505, 625336668),
  (`RhoFloor.Track114.line_return, 7780718233813017735, 1370487966214364045, 4138665622),
  (`RhoFloor.Track114.plane_return, 7761346995440540808, 12327246454053851764, 3166612437),
  (`RhoFloor.Track114.fixed_return, 1839118407177217326, 16600563869050517275, 2542324278),
  (`RhoFloor.Track114.read_small, 7778001199431415382, 16837972223404283105, 482189571),
  (`RhoFloor.Track114.linearize, 5885069230730510003, 6499423201707915293, 2599564256),
  (`RhoFloor.Track114.log_growth, 4974856273368793862, 13454065552766995229, 1511688527),
  (`RhoFloor.Track114.delta_gate, 8461820714725930514, 17039901250750423980, 4126155516),
  (`RhoFloor.Track114.active_pin, 2282869091939961795, 14497117426326410907, 3398550495),
  (`RhoFloor.Track114.inactive_pin, 12882148485780048109, 4615343831441108690, 2096409305),
  (`RhoFloor.Track114.checked_trace, 18385549282925161937, 15180223579336053034, 893824421),
  (`RhoFloor.Track114.guessed_characters, 14435025477794889256, 3111437525999455621, 3522208392),
  (`RhoFloor.Track114.shear, 3569451309839954614, 1114770385308676803, 4159616385),
  (`RhoFloor.Track114.orient_raw, 2781598474683135902, 3190581011832785095, 1228707708),
  (`RhoFloor.Track114.pin, 17464271156590196304, 4429469678061766168, 2327980166),
  (`RhoFloor.Track114.two_point, 14972568356426122590, 4337609728778177685, 527947760),
  (`RhoFloor.Track114.both_sides, 2409177782779842784, 18241330677605797214, 3123882865),
  (`RhoFloor.Track114.pinned_bijection, 10541632244749521242, 4554000159646051070, 234375060),
  (`RhoFloor.Track114.common_free, 14256310695837285724, 5628117781901187643, 4222087161),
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
  (`RhoFloor.Track114.transpose_scan, 9890832847315312997, 395817066798263147, 3563042133),
  (`RhoFloor.Track114.reverse_phase, 11838294229183403628, 1926898968345651313, 4181455086),
  (`RhoFloor.Track114.clause_gap, 334912730719025916, 16476691307637798728, 968090514),
  (`RhoFloor.Track114.route_shift, 2235895650827223533, 6062150390622229222, 3222810172),
  (`RhoFloor.Track114.travel_cons, 12630554323781188534, 4497043221481462405, 2340120524),
  (`RhoFloor.Track114.route_cost, 5866114531683740231, 15761832150018385788, 272275292),
  (`RhoFloor.Track114.routed_clause, 8485085503860891783, 59822592875556336, 1048944868),
  (`RhoFloor.Track114.honest_route, 7880561576462973158, 17600274109093675011, 1446710890),
  (`RhoFloor.Track114.routed_sound, 16511899947820090635, 17073526872884493522, 1865235001),
  (`RhoFloor.Track114.routed_witness, 11734751316564658008, 14581717504680969159, 4118858241),
  (`RhoFloor.Track114.reverse_solution, 11564778609118341384, 8644669586230703664, 2155697739),
  (`RhoFloor.Track114.transcript_bits, 5436949585004033862, 9043609298684059474, 2601195715),
  (`RhoFloor.Track114.rank_pressure, 1435673864176329682, 12668784158765100042, 1251232637),
  (`RhoFloor.Track114.reference_bit, 11051243053040365228, 8985439908330741749, 2554360338),
  (`RhoFloor.Track114.discount_add, 502746249297973942, 2772278062366468808, 3588893376),
  (`RhoFloor.Track114.rounded_upper, 6804092705265857399, 17332573789126689005, 4025062580),
  (`RhoFloor.Track114.paid, 724278504727110905, 511112778158218345, 1678851275),
  (`RhoFloor.Track114.rank_two_price, 1968792078787461557, 4145823852646658988, 4259956924),
  (`RhoFloor.Track114.rank_three_price, 3247638453957267379, 1372943467113053881, 3594926361),
  (`RhoFloor.Track114.fibonacci_price, 3916242133312306800, 7362007445744850171, 2892714266),
  (`RhoFloor.Track114.paid_tree, 6609783673742793322, 17853081859821751918, 3670915925),
  (`RhoFloor.Track114.common_fibers, 753564232298564589, 2133730648083510470, 922797373),
  (`RhoFloor.Track114.prune_level, 1619938985333694830, 6149327812663372897, 1631968941),
  (`RhoFloor.Track114.warning_direction, 7826877255725269098, 15308313302949479486, 3816699926),
  (`RhoFloor.Track114.constant_subflat, 7239956418435344597, 1054434407267793225, 3197334164),
  (`RhoFloor.Track114.cell_exact, 5768512131887578766, 4772632229084276977, 555838078),
  (`RhoFloor.Track114.pair_sum, 17864043267508259381, 5309987469739280534, 402980257),
  (`RhoFloor.Track114.triangular_substitution, 14834826382346204274, 18357722013296446927, 1698515068),
  (`RhoFloor.Track114.one_raw_form, 17870907340894973340, 18349436669694094177, 1797784708),
  (`RhoFloor.Track114.unary_gap, 14081111931157979704, 3261483960809959595, 3989548401),
  (`RhoFloor.Track114.binary_inverse, 4220710350113455045, 18040707291833105348, 3823855913),
  (`RhoFloor.Track114.unary_inverse, 2122301743503979154, 4076420510357497289, 1072417678),
  (`RhoFloor.Track114.gate_expansion, 5137193180697543370, 17086955769967210579, 722275927),
  (`RhoFloor.Track114.affine_expansion, 2957632020606532234, 6212956370466600836, 3064223424),
  (`RhoFloor.Track114.system_walsh, 16548180581720157425, 2571641773432995050, 556827417),
  (`RhoFloor.Track114.joint_rank, 5824278814375611628, 3379508018761554476, 2181666109),
  (`RhoFloor.Track114.fiber_cancellation, 11949565020972245296, 7951624521389951194, 4055223990),
  (`RhoFloor.Track114.scan_weight, 6067115934096542991, 14512077642019602902, 2918876789),
  (`RhoFloor.Track114.scan_dimension, 6596032681018853511, 5449077163533635913, 1620193583),
  (`RhoFloor.Track115.support_cover, 1585242823680456817, 17033715361040496892, 2219930645),
  (`RhoFloor.Track115.squared_prefix, 13906336772326059641, 5622495966507920164, 2186827862),
  (`RhoFloor.Track115.signed_intersections, 1557407147017881326, 1725054536688994659, 2168321378),
  (`RhoFloor.Track115.adaptive_extension, 2061588157159914437, 16130433589370231397, 1255655320),
  (`RhoFloor.Track115.tree_size, 14097650937625829115, 11894001949949517675, 1759361594),
  (`RhoFloor.Track115.funding_raw, 5536024632434771265, 6650901325152017008, 2002151271),
  (`RhoFloor.Track115.funding_sub, 11130508365324197425, 13349987844442691063, 1359815001),
  (`RhoFloor.Track115.funding_add, 13723019912211036233, 16137442374428170481, 2075243985),
  (`RhoFloor.Track115.transport_bit, 6510758767271304098, 15612616333827687234, 2629614356),
  (`RhoFloor.Track115.bypass, 3597644323061932954, 7037088699414004628, 2157529926),
  (`RhoFloor.Track115.zero_step, 10927531862808140721, 17920185384199784995, 872145535),
  (`RhoFloor.Track115.seal_cost, 12678208720014998016, 11046381612225532333, 2938174194),
  (`RhoFloor.Track115.retire_left, 13018088631972514340, 2466606049868079348, 1607637927),
  (`RhoFloor.Track115.retire_product, 8342668826576227325, 9190573511555314689, 3105354657),
  (`RhoFloor.Track115.restriction, 483569465864114777, 9831463927497703916, 2859524735),
  (`RhoFloor.Track115.unlabeled_test, 13133021270627933804, 1730190315660492245, 3729279196),
  (`RhoFloor.Track115.dictionary_subtraction, 10087581647075715497, 7979382993464649775, 858422828),
  (`RhoFloor.Track115.one_label, 588023217389668298, 14300897607459747702, 1392079329),
  (`RhoFloor.Track115.descending, 2960609707552662905, 3877066115630729998, 1222802107),
  (`RhoFloor.Track115.fill_cells, 1831988268017057767, 3484354501217029538, 2218559707),
  (`RhoFloor.Track115.marginal, 1750339705931398013, 3265585690219603493, 504252149),
  (`RhoFloor.Track115.collapse_pins, 18200279755086897891, 13352989029382829943, 304481642),
  (`RhoFloor.Track115.small_block_probabilities, 649912196241511775, 15367093930137862730, 184188956),
  (`RhoFloor.Track115.block_cases, 6657967786327206493, 1730960785382026735, 756482712),
  (`RhoFloor.Track115.union_exponent, 7686876898327980465, 16951594319634761987, 1602689805),
  (`RhoFloor.Track115.no_quadratic_collapse, 2995549176145684246, 332594035687480950, 3060848857),
  (`RhoFloor.Track115.simultaneous_blocks, 545717034864138958, 13252186344643953569, 2197499440),
  (`RhoFloor.Track115.leading_boundary, 7035463864022485168, 3942284473441154012, 1098205655),
  (`RhoFloor.Track115.greedy_rows, 9017863977562556689, 1685594483540570806, 3623278890),
  (`RhoFloor.Track115.split_columns, 3151681029070643156, 2142989423486093296, 575357683),
  (`RhoFloor.Track115.graph_equivalence, 11835372937600480391, 1661124129495654349, 2099025580),
  (`RhoFloor.Track115.bypass_on_graph, 11427818002690833904, 13816909190332721030, 3636615109),
  (`RhoFloor.Track115.graph_only_example, 14510646341995645438, 518129094798468655, 827502961),
  (`RhoFloor.Track115.correction_rank, 7087305754936682390, 707928525343448853, 2699571889),
  (`RhoFloor.Track115.determinant_mean, 1942245523102719596, 3033880947008724386, 3187817652),
  (`RhoFloor.Track115.product_probability, 10227910849952297677, 3360200502175997252, 3659941612),
  (`RhoFloor.Track115.top_difference, 2927848816197573545, 5225989341465434510, 1522615764),
  (`RhoFloor.Track115.sampling_obstruction, 15211197758495219272, 5033987092880936110, 1145074020),
  (`RhoFloor.Track115.density_difference, 1431086917071068429, 6325255121810327119, 2907618211),
  (`RhoFloor.Track115.rare_cost, 5938704858521548844, 13567586711928154007, 1463874781),
  (`RhoFloor.Track115.projected_moment, 16798852002147624360, 1921898130057395651, 827686367),
  (`RhoFloor.Track115.holder_clock, 17333099229619439055, 6056541318283464552, 75562417),
  (`RhoFloor.Track115.binary_ceiling, 10175989931336502618, 13481440873794263719, 322690550),
  (`RhoFloor.Track115.no_checks, 7533824364613910906, 16965295451395246463, 2439562056),
  (`RhoFloor.Track115.scan_start, 6499217641453189886, 8399451540222672511, 3883290631),
  (`RhoFloor.Track115.isolated, 10406528435378505660, 3084570845653206945, 286329620),
  (`RhoFloor.Track115.gaussian_pivot, 3885298099772148131, 17723455798950134753, 3763416194),
  (`RhoFloor.Track115.full_scan, 18267303940974358141, 3333770892814378599, 1758773974),
  (`RhoFloor.Track115.joint_trials, 511307392783443980, 466874657992138132, 2601898780),
  (`RhoFloor.Track115.split_domains, 1368406145902062545, 4970010057992502515, 3231336533),
  (`RhoFloor.Track115.prune_sound, 3792159561135042583, 219874923597312839, 317577941),
  (`RhoFloor.Track115.all_skipped, 8118757883667775840, 14970521592097127532, 3114350698),
  (`RhoFloor.Track115.exact_work, 16625863630698933079, 6133681432987571319, 1107467954),
  (`RhoFloor.Track115.pascal_weight, 8061654347511235080, 5316939204702212303, 243313578),
  (`RhoFloor.Track115.direction_test, 14586894908297163647, 9050610914314495198, 2980396899),
  (`RhoFloor.Track115.common_zero, 8420291496043308636, 12629957676946320972, 990881123),
  (`RhoFloor.Track115.correction_bound, 16186789753834162771, 18106294151760412467, 4108958606),
  (`RhoFloor.Track115.shared_restriction, 8300460592913996725, 3052015567811009752, 757069420),
  (`RhoFloor.Track115.finite_structural, 6294047436211764188, 4395148604703961239, 358710962),
  (`RhoFloor.Track115.operand_width, 7473214332589455489, 2507022929993986762, 3124785567),
  (`RhoFloor.Track115.narrow_example, 16502032545734960651, 2385692712953565657, 806097529),
  (`RhoFloor.Track115.neighbor_caps, 10730521060176637315, 3667167783349208252, 2692147537),
  (`RhoFloor.Track115.joint_neighbors, 629895616877494906, 6779996924572649053, 993581055),
  (`RhoFloor.Track115.overlap_keys, 10383701781363379013, 5554431725521648857, 974818236),
  (`RhoFloor.Track115.multitape_cutoff, 10163020787464185046, 7107840906637879054, 903605443),
  (`RhoFloor.Track115.hard_paths, 12828532319450840319, 5883861152994536653, 2028449853),
  (`RhoFloor.Track115.capped_rank, 16972863351509325096, 13310666654217569149, 378304355),
  (`RhoFloor.Track115.five_overlap, 1440924115783214936, 8731460397233960309, 4165848614),
  (`RhoFloor.Track115.symmetrize, 7497573588485602205, 8595606060631837089, 2689114701),
  (`RhoFloor.Track115.hash_isolation, 8475166606030834805, 12529496959438270443, 2074120390),
  (`RhoFloor.Track115.hash_halving, 11881635075411295817, 5403902011450680138, 1936887416),
  (`RhoFloor.Track115.representative_flip, 16656939635682286358, 13152491584739741264, 1845433333),
  (`RhoFloor.Track115.squared_insertion, 13519726295389509138, 1895786750536097944, 1389813248),
  (`RhoFloor.Track115.fourth_moment, 12052209979192421343, 1498637063958110400, 3798002077),
  (`RhoFloor.Track115.translate_average, 14236649858983887845, 4355022839169304258, 2835871448),
  (`RhoFloor.Track115.every_sign, 7633234519417983446, 17215345824384160725, 4233317720),
  (`RhoFloor.Track115.independent_minimum, 11671830111124824020, 14852046909318223727, 3901748192),
  (`RhoFloor.Track115.perfect_sum, 11508818263384187252, 12830998897729990331, 3467530231),
  (`RhoFloor.Track115.prescriptions, 4399617602406396077, 9422084848301263044, 2538037719),
  (`RhoFloor.Track115.syndrome_intersection, 17426351404926535934, 8584488181952056282, 2721361340),
  (`RhoFloor.Track115.full_pair, 1072540156410001537, 12785839166666193692, 3020253389),
  (`RhoFloor.Track115.majority_optimal, 1397176026320484363, 16236534789378870858, 1813539704),
  (`RhoFloor.Track115.unequal_images, 14676318937112519310, 13532485397023721719, 1956292004),
  (`RhoFloor.Track115.uniform_translate, 15789143413503052543, 13706677052130743156, 222150959),
  (`RhoFloor.Track115.toggle_tight, 2015313027117621562, 13872525536028999382, 2574619315),
  (`RhoFloor.Track115.inverse_bins, 17285097695740233531, 14346136503009610489, 3281324477),
  (`RhoFloor.Track115.rare_label, 7736195029629722513, 15526807226920990867, 2903245544),
  (`RhoFloor.Track115.rare_certificate, 18125390792295413861, 9794682188678698095, 3471939103),
  (`RhoFloor.Track115.two_clocks, 9975339528580081308, 17125202894534960838, 4247445172),
  (`RhoFloor.Track115.minimal_sampler, 11423389128083072865, 9827686488258873785, 3498907713),
  (`RhoFloor.Track115.sign_gap_tv, 3660808686851524967, 8047496109518167569, 3081769932),
  (`RhoFloor.Track115.reverse_unique, 6438615897504468186, 8248602791247976832, 3003978729),
  (`RhoFloor.Track115.live_only, 15811321174126183214, 16410340256851259869, 1520897087),
  (`RhoFloor.Track115.projected_unique, 12360873000733380994, 4929113755227398457, 2578174009),
  (`RhoFloor.Track115.omitted_recovery, 3068003262177627639, 5340712521754921804, 3814007412),
  (`RhoFloor.Track115.row_identity, 15807870088684225551, 5214850291499345865, 3819401225),
  (`RhoFloor.Track115.mask_phase, 10724943033268361181, 7291819183334539536, 739179002),
  (`RhoFloor.Track115.insert_tests, 2902309287210632196, 12163493516866669879, 2803027472),
  (`RhoFloor.Track115.bent_slice, 14377507129293810828, 16009144441366423646, 2668683584),
  (`RhoFloor.Track115.hidden_slice, 60124592549473589, 10113272812942741509, 1951126941),
  (`RhoFloor.Track115.toggle_influence, 5037461130778193767, 11777517814688740570, 656505731),
  (`RhoFloor.Track115.oracle_adversary, 18158039703957037687, 4736237569742831470, 263244565),
  (`RhoFloor.Track115.truncation, 8617870738511059111, 15020415561522832957, 342130137),
  (`RhoFloor.Track115.repeated_slots, 16891979121844075769, 6064136750050282795, 245101465),
  (`RhoFloor.Track115.single_slot, 699619199230943092, 4726944368004848573, 2234350325),
  (`RhoFloor.Track115.first_shared, 17313678023834126639, 18063078889517211246, 669550650),
  (`RhoFloor.Track115.first_unique, 10426807776269252920, 3156263268963878275, 1385062259),
  (`RhoFloor.Track115.charge_sandwich, 12686046187164870492, 14198741367240663142, 2766404530),
  (`RhoFloor.Track115.recursive_bounds, 1227203246218500877, 16473770841474429675, 2125671777),
  (`RhoFloor.Track115.disjoint_odd, 12861073342001737513, 8884391168629604384, 2196782354),
  (`RhoFloor.Track115.mass, 2927582607792879747, 11513423136319523705, 3290668859),
  (`RhoFloor.Track115.known_discount, 152601551691535164, 14544944921882917758, 3417430071),
  (`RhoFloor.Track115.interpolate_leaf, 17289670650229237200, 5038714597720401995, 1239754871),
  (`RhoFloor.Track115.history_bound, 4834201920903716231, 8485396989907395081, 1166857669),
  (`RhoFloor.Track115.translated_clock, 5142664745207963667, 14001830260384481579, 1098766108),
  (`RhoFloor.Track115.empty_clock, 6600222009131522708, 13154048712549092771, 3519827860),
  (`RhoFloor.Track115.second_success, 3391202670380598271, 8896891079207190148, 3794483441),
  (`RhoFloor.Track115.beta_bound, 12116486081970579440, 15006667312303445998, 2018086215),
  (`RhoFloor.Track115.idle_bound, 1248773577137283670, 5242490006003697137, 3217222092),
  (`RhoFloor.Track115.late_bound, 9846156969649717766, 126159089461432283, 2373677049),
  (`RhoFloor.Track115.multiplier, 9372991249226991722, 535890529192554306, 4168541675),
  (`RhoFloor.Track115.exact_rate, 8052466543858782539, 6717756793057370584, 403513881),
  (`RhoFloor.Track115.thresholds, 6169119293508033501, 16435229113905461686, 235878696),
  (`RhoFloor.Track115.general_moment, 13970192128481415430, 13195613085190865952, 311757291),
  (`RhoFloor.Track115.bare_moment, 9482196857180714206, 9945921723771179337, 3254250878),
  (`RhoFloor.Track115.filtered_splice, 13611693543846297465, 15142128767538540722, 246394277),
  (`RhoFloor.Track115.interface_iff, 8587518382638763448, 3193447966514301306, 412487356),
  (`RhoFloor.Track115.syndrome_cover, 10827589801055818197, 10325515141161363860, 1284295402),
  (`RhoFloor.Track115.equality_cover, 4816848181822787529, 17569691384005017957, 399361442),
  (`RhoFloor.Track115.Tagged.equal_slices, 15404806751661307512, 8553022686681188725, 702612293),
  (`RhoFloor.Track115.Tagged.tag_filter, 17802038249602983632, 16187240817553711997, 2267681421),
  (`RhoFloor.Track115.Tagged.splice_evasion, 14641636205389428710, 5378692240447828467, 837575907),
  (`RhoFloor.Track115.avg_mono, 10892812187754900004, 9488637381075181707, 2474291507),
  (`RhoFloor.Track115.avg_square, 9351537682814269658, 18383878110520755845, 2964377949),
  (`RhoFloor.Track115.dyadic_jensen, 11921388708978507496, 13730405380328750674, 2462227403),
  (`RhoFloor.Track115.square_difference, 3514168442912577160, 1738268564767929742, 2318140628),
  (`RhoFloor.Track115.cube_step, 11189204025085335784, 6824888202700023390, 3182862980),
  (`RhoFloor.Track115.differences, 15209484563206831421, 4835420216026789315, 3375622359),
  (`RhoFloor.Track115.disappears, 18176393959920335758, 1951650361954694488, 3764070658),
  (`RhoFloor.Track115.lower_degree, 10862454188869544297, 5890394946315977693, 2249764387),
  (`RhoFloor.Track115.determinant_test, 10073272485348598778, 3314146554219705971, 92359504),
  (`RhoFloor.Track115.determinant_count, 11771549884066013719, 4659627225487381614, 2380578668),
  (`RhoFloor.Track115.exact_structural, 3634464388035701106, 3566338768578100159, 1010713818),
  (`RhoFloor.Track115.projected_bound, 651463905344307132, 11572589847310096810, 2435868050),
  (`RhoFloor.Track115.alternating_obstruction, 1198351866969582894, 147745367371995337, 257625891),
  (`RhoFloor.Track115.wide_seal, 2525273100554624101, 6215400227336122355, 1529559419),
  (`RhoFloor.Track115.rank_tradeoff, 4473832622646757552, 2217319349483903465, 1321909008),
  (`RhoFloor.Track115.uniform_correction, 6974159865241677336, 15593300938764927513, 1905840287),
  (`RhoFloor.Track115.pair_clock, 3096359645509437895, 8298855437881208387, 957777480),
  (`RhoFloor.Track115.conditional_williams, 14628102675148372673, 737252023474321177, 685670114),
  (`RhoFloor.Track115.interface_instance, 9914210311167288036, 5404820445080817967, 771213022),
  (`RhoFloor.Track115.finite_gap, 7287117361105924848, 1772101909339509878, 2653444027)]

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
  let expected := if roots == #[cap] then 30380 else 30503
  unless seen.size == expected do throw (IO.userError s!"Closure changed {seen.size}")
  if printText then IO.println s!"Closure {seen.size} constants, assumptions {base.qsort Name.lt}"

private def checkProof (printText : Bool) (env : Environment) (source : Std.HashSet Name) : MetaM Unit := do
  let some ci := env.checked.get.constants.find? cap | throwError "Missing master"
  let some body := ci.value? true | throwError "Missing master body"
  unless hash ci.type == 2730999763 && hash body == 1054828587 do throwError "Master changed"
  let doc ← IO.FS.readFile "sketches/frontier_tracks/track115_seam25a_shared_root_paired_mc_and_aggregate_verifiers/TRACK115_BRIEF.md"
  let [_, tail] := doc.splitOn "## Ordered signatures\n\n```text\n" | throwError "Missing signatures"
  let [block, _] := tail.splitOn "\n```" | throwError "Signature terminator"
  let lines := (block.splitOn "\n").toArray
  unless lines.size == pins.size && source.size == pins.size && pins.size == 279 do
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
    if (`RhoFloor.Track115).isPrefixOf (privateToUserName n) && !names.contains n then
      throwError "Outside inventory {n}"
  for (n,ci) in env.checked.get.constants.map₂.toList do
    match ci with
    | .defnInfo _ | .thmInfo _ | .inductInfo _ | .ctorInfo _ | .recInfo _ | .quotInfo _ => pure ()
    | _ => throwError "Unexpected local declaration {n}"
  unless roots.size == 488 && names.size == 488 && names.contains cap &&
      numPrivate == 133 && mods.size == 24 && source.size == 152 do
    throwError "Unexpected kernel inventory {roots.size} / {names.size}"
  if printText then IO.println s!"PASS {mods.size} modules, {names.size} declarations ({numPrivate} private)"
  -- Imported lemmas are cited directly, without generating aliases.
  for (n,_,_,_) in pins do
    if (`RhoFloor.Track114).isPrefixOf n then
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
  let stamp : UInt64 := 2828445829485020273
  let [front, tailText] := source.splitOn ("let stamp " ++ ": UInt64 := ")
    | throwError "Invalid source marker"
  let digest := hash (front ++ (tailText.dropWhile Char.isDigit).toString)
  unless digest == stamp do throwError "Audit source seal {digest}"
