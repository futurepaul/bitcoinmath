import Lean
import RhoFloor.Frontier.Track111

-- Dependency traversal and final parser check adapted from Tracks 103 and 108.
open Lean Meta Elab Command

run_cmd do
  if (← getFileMap).source.contains ("#ex" ++ "it") then
    throwError "Unexpected early exit"

private def umbrella := `RhoFloor.Frontier.Track111
private def cap := `RhoFloor.Track111.track111_master_capstone

private def inventory : Array (Name × Nat × Nat × UInt64) := #[
  (`RhoFloor.Frontier.Track111, 1, 0, 270357921054280369),
  (`RhoFloor.Frontier.Track111Spectrum, 18, 4, 14064436079627817909),
  (`RhoFloor.Frontier.Track111Paths, 17, 4, 12776058234817331404),
  (`RhoFloor.Frontier.Track111History, 18, 10, 3482912269596343071),
  (`RhoFloor.Frontier.Track111Encoding, 6, 0, 2010823495531816554),
  (`RhoFloor.Frontier.Track111Bias, 12, 4, 17726936706539781724),
  (`RhoFloor.Frontier.Track111Certificates, 27, 4, 15300845121031510382),
  (`RhoFloor.Frontier.Track111Quadratic, 29, 4, 5168089924135407097),
  (`RhoFloor.Frontier.Track111Counting, 24, 8, 4212017939701503986),
  (`RhoFloor.Frontier.Track111Degree, 42, 11, 7109099162789001013),
  (`RhoFloor.Frontier.Track111Reverse, 47, 15, 1719479613807994753),
  (`RhoFloor.Frontier.Track111Recursion, 22, 7, 6790960461001856412),
  (`RhoFloor.Frontier.Track111Growth, 10, 2, 10479822973596766356),
  (`RhoFloor.Frontier.Track111Storage, 21, 7, 6437938376201901412),
  (`RhoFloor.Frontier.Track111Schedule, 6, 2, 13955157295855028007),
  (`RhoFloor.Frontier.Track111Menus, 20, 9, 8150176976681716848),
  (`RhoFloor.Frontier.Track111Threshold, 11, 7, 10056904738747141441),
  (`RhoFloor.Frontier.Track111Merger, 32, 21, 1166890055891360055),
  (`RhoFloor.Frontier.Track111Mixed, 45, 27, 4104378424340465668),
  (`RhoFloor.Frontier.Track111Tests, 13, 6, 16156428034011892557),
  (`RhoFloor.Frontier.Track111Universal, 9, 2, 4273565654864798689),
  (`RhoFloor.Frontier.Track111Witnesses, 12, 2, 5912489994872249968),
  (`RhoFloor.Frontier.Track111Separation, 15, 5, 2590512952088194248)]

-- Name, rendered signature, full kernel type representation and proof hash.
private def pins : Array (Name × UInt64 × UInt64 × UInt64) := #[
  (`RhoFloor.Track111.spectral_edges, 17164637081689962126, 13616457329119103089, 933126331),
  (`RhoFloor.Track111.density_threshold, 1622671131173396939, 11877805824230410701, 2242217160),
  (`RhoFloor.Track111.absolute_strength, 2521032982558005521, 9397910745615457257, 217666085),
  (`RhoFloor.Track111.edge_superposition, 8679822570172480538, 1025443452191909124, 2652776494),
  (`RhoFloor.Track111.equal_fibers, 12630974099585858914, 6033104107254892207, 2588688324),
  (`RhoFloor.Track111.uniform_projection, 8243391889239125421, 9881996727152526649, 2004718969),
  (`RhoFloor.Track111.lookup_price, 12054949854383161108, 12895632539141371122, 2818758019),
  (`RhoFloor.Track111.label_dimension, 5704884627839983341, 9305658776087445124, 2105066101),
  (`RhoFloor.Track111.vanishing_bill, 15822747766526169669, 6425326694268265887, 222342218),
  (`RhoFloor.Track111.visited_fixed, 4218772686754152936, 3900870206712077124, 3811150086),
  (`RhoFloor.Track111.interval_fixed, 4261724738361791590, 8832740915337391732, 3681229605),
  (`RhoFloor.Track111.suffix_avoids_union, 17968827295226355063, 9490541057272877462, 2459496936),
  (`RhoFloor.Track111.completion_edge, 13511946160279896671, 12079682327847025320, 2999504626),
  (`RhoFloor.Track111.dummy_free, 13116945549399621008, 7197732561091350202, 3488303695),
  (`RhoFloor.Track111.completion_size, 4987965137618011009, 11463424645280399678, 4273603221),
  (`RhoFloor.Track111.overshoot, 10327218463549510114, 11755599203280146950, 587773550),
  (`RhoFloor.Track111.overshoot_width, 9758025712320152496, 14792245672165343092, 3025519111),
  (`RhoFloor.Track111.cartesian_paths, 5711155170271376469, 14018844644436701862, 683032756),
  (`RhoFloor.Track111.small_interval, 335229566728826031, 2137154075734872978, 1915173162),
  (`RhoFloor.Track111.cover_mass, 105356048207385624, 10147976595181904460, 1444577759),
  (`RhoFloor.Track111.adaptive_bound, 13798189767824697103, 2690634877049275793, 3840139951),
  (`RhoFloor.Track111.saving_log, 13353508444116680902, 3613795719872220580, 1777132660),
  (`RhoFloor.Track111.rank_loss, 14726892801477529796, 14350424696734201008, 3695322920),
  (`RhoFloor.Track111.history_budget, 4262277841947288590, 12607521604460044550, 2014748551),
  (`RhoFloor.Track111.rank_states, 6887757565298959159, 1424763421398642951, 1732746660),
  (`RhoFloor.Track111.weight_permutation, 1474581210325349001, 8290198918838214673, 2425677295),
  (`RhoFloor.Track111.history_language, 11871113883623803795, 13812557779461734212, 3503571054),
  (`RhoFloor.Track111.fiber_pairs, 9045468242688444349, 11090769213690903482, 1475109496),
  (`RhoFloor.Track111.two_hash_cell, 2002297413901653472, 10456263257687570847, 3138383610),
  (`RhoFloor.Track111.endpoint_rank, 16176586573814039046, 16655369167164270697, 2762982038),
  (`RhoFloor.Track111.same_weight_shuffle, 10828373097072483136, 14878484394311909181, 2703532300),
  (`RhoFloor.Track111.conditional_rank, 6343182451808829465, 368802058173462751, 1062741222),
  (`RhoFloor.Track111.mass_telescope, 14355975898749065514, 6068001607305835746, 4118276159),
  (`RhoFloor.Track111.code_bucket, 4782940232586487374, 12404622800601620929, 3667111440),
  (`RhoFloor.Track111.small_history_machine, 14369266996960411177, 8697692087567949633, 3188145365),
  (`RhoFloor.Track111.mask_evaluation, 16949297128173050970, 12549550727123436987, 292262856),
  (`RhoFloor.Track111.cancel_sign, 7924836584661533429, 15356602849423244889, 294027183),
  (`RhoFloor.Track111.seed_bias, 17792084875078894504, 7783104364104053784, 338102833),
  (`RhoFloor.Track111.bias_scale, 10503770956299148926, 14061907873774343258, 179738734),
  (`RhoFloor.Track111.atom_from_parities, 12221815085529317275, 10137782704914274854, 2876227417),
  (`RhoFloor.Track111.bias_union, 17909733130858421803, 6821216647841458681, 3973405808),
  (`RhoFloor.Track111.ordinary_payload, 13628104586641524894, 13983051611556557339, 3123966443),
  (`RhoFloor.Track111.raw_payload, 15064836566120475517, 4180835185063576683, 3949559732),
  (`RhoFloor.Track111.total_bits, 7667272959077730871, 495105695096755449, 1208231937),
  (`RhoFloor.Track111.affine_expansion, 1795313182235763549, 12923440265108012271, 3774675151),
  (`RhoFloor.Track111.exception_dimension, 3967923403065006395, 5694748482838937733, 1799424073),
  (`RhoFloor.Track111.walk_halves, 9301845373621931338, 9960486872022338426, 2717147031),
  (`RhoFloor.Track111.singleton, 1806379919234073755, 13797056979814583291, 796572759),
  (`RhoFloor.Track111.tree_count, 13525378316396270049, 14571542676386082480, 3482562292),
  (`RhoFloor.Track111.sparse_price, 16366623683832088884, 15775816250037484773, 640345322),
  (`RhoFloor.Track111.many_tables, 1682021538513967756, 1978686994403183673, 1805127018),
  (`RhoFloor.Track111.pivot_solution, 2846474272009390638, 16096540558211344342, 3868692473),
  (`RhoFloor.Track111.strict_escape, 15827258643865213949, 13764744896185911654, 2907358752),
  (`RhoFloor.Track111.polar_identity, 6277273333911684814, 3678269663928982164, 2042861655),
  (`RhoFloor.Track111.polar_rank, 1869657244330924501, 10477687577984750698, 1262837415),
  (`RhoFloor.Track111.rank_loss_comp, 15022843901138919705, 9417062852089125174, 1652253151),
  (`RhoFloor.Track111.block_rank, 14638106437630178611, 3905097523192861908, 1867699877),
  (`RhoFloor.Track111.two_inputs_fail, 11845185007903910873, 2728101376616225580, 1515639573),
  (`RhoFloor.Track111.old_width_one, 12869542524102307379, 11811848858696290579, 3975534174),
  (`RhoFloor.Track111.private_select, 15710836255473602680, 6169972058554316613, 234309690),
  (`RhoFloor.Track111.finite_separation_cost, 12077991203124377251, 16041416945162687226, 3201900230),
  (`RhoFloor.Track111.hierarchy_time, 1690731452799892908, 6850202986905893795, 2537363068),
  (`RhoFloor.Track111.pair_margin, 4294186467296661712, 2288282786236428163, 1510844981),
  (`RhoFloor.Track111.short_mismatch, 7563638653584411985, 11339276344405604414, 1924677321),
  (`RhoFloor.Track111.direct_list_transfer, 2355990036239292667, 2849097361449760718, 1860798505),
  (`RhoFloor.Track111.chunk_product, 8403870224022256663, 8890634893073559368, 1991489262),
  (`RhoFloor.Track111.chunk_zero, 17217958978636845546, 9272333030710355348, 1178939831),
  (`RhoFloor.Track111.sharp_path, 5603211641590508687, 2822532947276369607, 2285941098),
  (`RhoFloor.Track111.additive_split, 9379541553677515881, 8246610302293503478, 2638495731),
  (`RhoFloor.Track111.relative_split, 577883792255467211, 3578921349098020828, 3769944848),
  (`RhoFloor.Track111.recurrence, 17873416109896025811, 5507751601762435985, 1418508766),
  (`RhoFloor.Track111.scalar_stop, 316164363733318503, 10860201815295519412, 3908490160),
  (`RhoFloor.Track111.tail_accuracy, 7685858551832744383, 7279739842014738191, 734708190),
  (`RhoFloor.Track111.tail_hole, 5585116211673846550, 2961461172652954296, 2538038651),
  (`RhoFloor.Track111.zero_reply, 3950217380321336592, 3061303230906973339, 987866811),
  (`RhoFloor.Track111.triangular, 11766441656471526566, 8472781302323936666, 1155328419),
  (`RhoFloor.Track111.minimum_counterexample, 5473832898303884085, 4399626774638511635, 601231125),
  (`RhoFloor.Track111.odd_top, 438479879325002138, 9594504003026391822, 484662347),
  (`RhoFloor.Track111.disjoint_degree, 2333725001622628047, 120195270670941496, 4089359203),
  (`RhoFloor.Track111.consecutive, 7447364927594564546, 1348345490756156417, 556855482),
  (`RhoFloor.Track111.rank_parity, 16791844151772756176, 2518473734374455924, 92643229),
  (`RhoFloor.Track111.raw_vanish, 12394281994616078783, 16076939646147128053, 3684226376),
  (`RhoFloor.Track111.bool_insert, 7369136631369565199, 1215691576779989080, 4257440774),
  (`RhoFloor.Track111.xor_free, 11431932359123433127, 17042681473143634741, 2697087389),
  (`RhoFloor.Track111.and_charge, 15583688189788378261, 7035757213726804469, 1111960703),
  (`RhoFloor.Track111.degree_bound, 9664467908880408708, 9884390319297678885, 3824073294),
  (`RhoFloor.Track111.literal_obstruction, 15352837267013021528, 16770389798124771924, 488688053),
  (`RhoFloor.Track111.screen_correct, 5480228280776145679, 1479957765969969586, 993342711),
  (`RhoFloor.Track111.aggregate_screen, 3584918329165534438, 11363828696453530249, 2859132358),
  (`RhoFloor.Track111.answer_tapes, 12474448683555390718, 1529455755657609643, 116384137),
  (`RhoFloor.Track111.remote_point, 8621601242223501272, 13983701782965475885, 875105956),
  (`RhoFloor.Track111.invert_tree, 447873341711573946, 1841980133207809695, 570789866),
  (`RhoFloor.Track111.doubling_hole, 758462343568052534, 1011286845479844966, 1159062447),
  (`RhoFloor.Track111.invert_chain, 10907821457457466513, 225722310336789625, 1806505988),
  (`RhoFloor.Track111.inversion_budget, 10169044247713892969, 13080663810473818892, 2500994688),
  (`RhoFloor.Track111.padded_mass, 6805438251136557821, 12627061976641715814, 2516759132),
  (`RhoFloor.Track111.range_test, 10000048501502644477, 8262405262288726629, 2759511537),
  (`RhoFloor.Track111.first_failure, 10254567218402017868, 15144269620929442106, 972032485),
  (`RhoFloor.Track111.unary_slices, 9060975186998895358, 4151343270020917741, 3570185804),
  (`RhoFloor.Track111.width_increases, 1329183254431608814, 5764822463274728028, 4156978778),
  (`RhoFloor.Track111.poly_absorb, 3334037688335986750, 5910881207481120992, 1937039687),
  (`RhoFloor.Track111.width_slack, 6730262375392583607, 11690119538145056265, 4201030580),
  (`RhoFloor.Track111.width_contract, 10939296980340202569, 13413446733654088410, 3537756183),
  (`RhoFloor.Track111.alpha_range, 7389574135023893299, 13252999657224970884, 3495579518),
  (`RhoFloor.Track111.fixed_depth, 16786398979554206123, 14178313262837203605, 977819073),
  (`RhoFloor.Track111.subexponential, 2462342648864697325, 15784544309019410085, 174046564),
  (`RhoFloor.Track111.conditional_cap, 8113104722363345991, 3727160985315375270, 1212919721),
  (`RhoFloor.Track111.avoid_consequence, 8679260745063421862, 16692264530207305642, 1276437255),
  (`RhoFloor.Track111.lookup_split, 5839031953702036046, 16279748377303798374, 2687174626),
  (`RhoFloor.Track111.packet_scale, 1563583397315634057, 14694282603082686271, 2530969196),
  (`RhoFloor.Track111.exponential_slack, 668730232399297838, 4083585840449270402, 802206152),
  (`RhoFloor.Track111.lookup_little, 16119655918721296067, 1667413838197434275, 2936520690),
  (`RhoFloor.Track111.nonlinear_little, 17942152260070497038, 16753897331642341662, 1370892206),
  (`RhoFloor.Track111.eventual_separation, 7815122720543497391, 2499295713137703172, 3374656624),
  (`RhoFloor.Track111.force_query, 12407548233649843408, 15907178541001620090, 1338802457),
  (`RhoFloor.Track111.final_oracle, 5576991554609498867, 2775885019997786990, 1025433607),
  (`RhoFloor.Track111.fresh_prefixes, 16524844788761690398, 13945466078239365173, 3597161823),
  (`RhoFloor.Track111.seal_table, 17748760030032660697, 6801515655779333075, 1757799535),
  (`RhoFloor.Track111.geometric_writes, 7398153863628707876, 8050808713571952933, 729675134),
  (`RhoFloor.Track111.endpoint_writes, 10761415377854533277, 14721986341934096353, 3429667083),
  (`RhoFloor.Track111.normalized_endpoint, 15627445194358983908, 14082932586929040765, 1577934628),
  (`RhoFloor.Track111.five_endpoint, 13168420966803125528, 8560004145752797845, 101255874),
  (`RhoFloor.Track111.increasing_cap, 14518469958332719548, 1858022016440902738, 81511107),
  (`RhoFloor.Track111.all_clock_room, 14407835101224971713, 438039703538343487, 812612031),
  (`RhoFloor.Track111.padded_clock, 15672370388947145781, 14037936126024568669, 2349164381),
  (`RhoFloor.Track111.store_fresh, 11542203955876120073, 14302359953469507739, 3415754753),
  (`RhoFloor.Track111.infinite_stages, 15073879945130043701, 18440292039990860043, 4198647585),
  (`RhoFloor.Track111.simultaneous_storage, 16227294210146870777, 1544943784822273378, 1678654662),
  (`RhoFloor.Track111.all_clocks_schedule, 4780989815728331094, 12131674592964873449, 1044124672),
  (`RhoFloor.Track111.disjoint_tests, 16968490869136150940, 14285399261027241116, 2426144956),
  (`RhoFloor.Track111.menu_hole, 11802879163835921455, 5859071308025839484, 2183106380),
  (`RhoFloor.Track111.restriction_diagonal, 15494155426793688397, 4222823360987154242, 1507000326),
  (`RhoFloor.Track111.literal_diagonal, 16271695549044875471, 15150366247367161976, 2930337481),
  (`RhoFloor.Track111.block_partition, 15465195553653297383, 7289496858423969719, 185875285),
  (`RhoFloor.Track111.prefix_menu, 1273228788984211613, 12564917703625114520, 1537431457),
  (`RhoFloor.Track111.prefix_clock, 13459162342601786535, 14905246245129160681, 589390018),
  (`RhoFloor.Track111.literal_threshold, 5212712538148730587, 9851062171526487412, 2026965528),
  (`RhoFloor.Track111.description_menu, 18317900896367185796, 13459327957402650929, 3122725063),
  (`RhoFloor.Track111.fanout_envelope, 5897782814824855405, 8356831396310340502, 1464572138),
  (`RhoFloor.Track111.projection_criterion, 2366170773966585106, 2928128208556904669, 2961234664),
  (`RhoFloor.Track111.log_block, 755670300962842732, 5211064918798457355, 4115357903),
  (`RhoFloor.Track111.block_work, 18324903287982259519, 13046237889626176185, 2060714382),
  (`RhoFloor.Track111.literal_failure, 17157003410211990362, 15391287462607354476, 2104626319),
  (`RhoFloor.Track111.least_sources, 17118153532420060514, 15694049178262228330, 4259596005),
  (`RhoFloor.Track111.binary_orbit, 7692042971148751111, 12225422801261893595, 3147543755),
  (`RhoFloor.Track111.missing_menu, 6893351197122420755, 16938749982016127896, 1124881846),
  (`RhoFloor.Track111.arity_cap, 14562839089459802164, 4323585367836241865, 1981583837),
  (`RhoFloor.Track111.side_information, 10970219708291696856, 62306289590340112, 1829590790),
  (`RhoFloor.Track111.side_linear, 10700368900239353931, 1395773515578822402, 1433214377),
  (`RhoFloor.Track111.price_marks, 4645640091198380299, 5299762960865975127, 358156102),
  (`RhoFloor.Track111.information_count, 13049744238960214572, 6844215949259841230, 3873014130),
  (`RhoFloor.Track111.fanout_excess, 4275105618411162827, 8303415134330771192, 3139446794),
  (`RhoFloor.Track111.local_marks, 121841122506239778, 2500782694506300623, 2805967564),
  (`RhoFloor.Track111.local_wires, 16098791520772762006, 11219281196564790770, 1986990571),
  (`RhoFloor.Track111.excess_identity, 2675894116895123474, 4361635921446735190, 20450418),
  (`RhoFloor.Track111.marked_account, 1116592105711878163, 7845441662225049465, 405376442),
  (`RhoFloor.Track111.shared_account, 3543286224441663773, 13247667601521114517, 381145368),
  (`RhoFloor.Track111.local_merger, 16795031194799591439, 10165908822141610685, 748415596),
  (`RhoFloor.Track111.merger_bill, 1107115804303813305, 9494907685115047287, 2674470608),
  (`RhoFloor.Track111.mixed_arithmetic, 17344370699481570275, 9765963651559168056, 3218060780),
  (`RhoFloor.Track111.mixed_lower_bound, 14834662183481787390, 334368051175324173, 3739867351),
  (`RhoFloor.Track111.above_budget, 582388489629420624, 14824017639078248885, 1075619988),
  (`RhoFloor.Track111.sharp_ledger, 15784000563293298801, 16050160368535682532, 3457832666),
  (`RhoFloor.Track111.assemble_tests, 15123160783106504660, 10201926801835980365, 270886789),
  (`RhoFloor.Track111.side_decoder, 10516177152529064968, 15117738304384445932, 2994943885),
  (`RhoFloor.Track111.one_bit_cut, 3918477681612503711, 556096879691559650, 1301437875),
  (`RhoFloor.Track111.tested_mixed, 798278160306029069, 8779827848486194416, 2644874352),
  (`RhoFloor.Track111.universal_tests, 1049357911380669898, 11738900293933555756, 283194697),
  (`RhoFloor.Track111.universal_mixed, 3959438520010058868, 13418086416931243605, 3935519382),
  (`RhoFloor.Track111.identity_projection, 5830000843589324252, 9563517317233425066, 93189436),
  (`RhoFloor.Track111.complete_bit_graph, 4644587912495949538, 15466198775530990071, 174052276),
  (`RhoFloor.Track111.one_record_walk, 15517473584257816567, 17102442895994079387, 2844520622),
  (`RhoFloor.Track111.odd_seven, 14010133689292660738, 4533662599293060385, 2102590326),
  (`RhoFloor.Track111.counter_path, 8686429869866421630, 6900497292243195271, 3568301696),
  (`RhoFloor.Track111.quadratic_split, 2763394314101471886, 16520165007957748397, 3274046766),
  (`RhoFloor.Track111.parent_once, 15250506781607543532, 11287571142414367251, 1444423527),
  (`RhoFloor.Track111.mixed_example, 5043222755967230666, 17556521791804804096, 3858944603),
  (`RhoFloor.Track111.simulation_example, 7809221314206640870, 6797262427994068942, 1203507285),
  (`RhoFloor.Track111.affine_separation, 905321179315826716, 5854165812423261776, 1248727685),
  (`RhoFloor.Track111.width_one_separation, 13719416082218666505, 7701260013730756329, 3465687739),
  (`RhoFloor.Track111.indexed_quadratic, 16808038056025634471, 13912578835254371817, 1446539462),
  (`RhoFloor.Track111.finite_features, 10028714594316526348, 11256412067006175240, 2773170322)]

private def render (n : Name) (ci : ConstantInfo) : MetaM String := withOptions
    (fun o => (((o.set `pp.maxSteps 500000).set `pp.deepTerms true).set `pp.explicit false).set `pp.width 10000) do
  let text := (← ppExpr ci.type).pretty 10000
  return s!"{n} : {text.replace "\n" " "}"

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

private def checkProof (printText : Bool) (env : Environment) (source : Std.HashSet Name) : MetaM Unit := do
  let some ci := env.checked.get.constants.find? cap | throwError "Missing master"
  let some body := ci.value? true | throwError "Missing master body"
  unless hash ci.type == 2654478384 && hash body == 1300249335 do throwError "Master changed"
  let doc ← IO.FS.readFile "sketches/frontier_tracks/track111_seam23c_adaptive_covers_affine_mixing_bridge_and_oracles/TRACK111_BRIEF.md"
  let [_, tail] := doc.splitOn "## Ordered signatures\n\n```text\n" | throwError "Missing signatures"
  let [block, _] := tail.splitOn "\n```" | throwError "Signature terminator"
  let lines := (block.splitOn "\n").toArray
  unless lines.size == pins.size && source.size == pins.size && pins.size == 182 do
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
  IO.println s!"PASS {seen.size} ordered signatures, kernel types, body hashes and direct proofs"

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
      if let .opaqueInfo _ := ci then throwError "Opaque {n}"
      let .thmInfo _ := ci | continue
      if !isPrivateName n && (Lean.declRangeExt.find? env n).isSome && n != cap then
        if source.contains n then throwError "Duplicate {n}"
        source := source.insert n
    roots := roots ++ data.constNames
  for m in env.header.moduleNames do
    if m.toString.startsWith umbrella.toString && !mods.contains m then throwError "Extra module {m}"
  for (n,_) in env.checked.get.constants do
    if Name.isPrefixOf `RhoFloor.Track111 n && !names.contains n then
      throwError "Outside inventory {n}"
  for (n,ci) in env.checked.get.constants.map₂.toList do
    match ci with
    | .defnInfo _ | .thmInfo _ => pure ()
    | _ => throwError "Unexpected local declaration {n}"
  unless roots.size == 457 && names.size == 457 && names.contains cap do
    throwError "Unexpected kernel inventory {roots.size} / {names.size}"
  IO.println s!"PASS {mods.size} modules, {names.size} declarations ({numPrivate} private)"
  checkProof printText env source
  dependencies env roots
  dependencies env #[cap]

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
  unless hash (String.Pos.Raw.extract source 0 pos) == 7767944577061331408 do
    throwError "Audit preamble changed"
