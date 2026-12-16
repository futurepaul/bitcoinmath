import Lean
import RhoFloor.Frontier.Track110

-- Validate the whole input in the first command after imports. Keep the
-- checked bytes so the executable can require the very same source at runtime.
private def checkedSource : String := by_elab
  let source := (← Lean.getFileMap).source
  let stamp : UInt64 := 17335793081698751566
  let [preamble, rest] := source.splitOn ("let stamp " ++ ": UInt64 := ")
    | throwError "Bad integrity marker"
  let canonical := preamble ++ (rest.dropWhile Char.isDigit).toString
  unless hash canonical == stamp do
    Lean.logError m!"Audit text changed {hash canonical}"
    return Lean.mkStrLit ""
  for token in ["#" ++ "exit", "ax" ++ "iom", "set_" ++ "option"] do
    if source.contains token then throwError "Unexpected audit token {token}"
  unless source.endsWith "fileMap := default } { env := env }\n" do
    throwError "Missing final audit command"
  return Lean.mkStrLit source

-- Audit traversal and dual signature checks adapted from Tracks 97, 101, 102 105, 107 and 108.
-- Ordered direct components. Pins include the rendered length, ordinary text,
-- fully explicit text and the complete constructor representation of the type.
private def typePins : Array (Lean.Name × Nat × UInt64 × UInt64 × UInt64) := #[
  (`RhoFloor.Track110.symbolic_count, 784, 4417536471674494253, 17927522153260415809, 1180701236956672014),
  (`RhoFloor.Track110.formal_example, 145, 8562462624845920063, 13288352487463753449, 8384850596272824354),
  (`RhoFloor.Track110.rank_example, 125, 6553247274191419981, 15562981307961898453, 14300696255337002674),
  (`RhoFloor.Track110.exposure_example, 89, 7967752780317097556, 1479164392177568977, 1260277451181402350),
  (`RhoFloor.Track110.low_example, 78, 18114349460547344039, 5359614075810844346, 17807684835671359333),
  (`RhoFloor.Track110.count_pairs, 150, 5284481410684290578, 7246101176388821397, 13570459016108121629),
  (`RhoFloor.Track110.fixed_gap_example, 144, 17451022404428977363, 3114685866025938748, 14369400259456001835),
  (`RhoFloor.Track110.bit_cancel, 72, 10022656525961538855, 13944668586290440838, 10225426689790318392),
  (`RhoFloor.Track110.bit_square, 72, 13389569678843149532, 17436183845951382011, 8191197174626662925),
  (`RhoFloor.Track110.sum_bits, 124, 14577614009740037704, 1245786069001695637, 940276572552911174),
  (`RhoFloor.Track110.cross_term, 176, 6524531297993643657, 8151515090988321310, 10005636106364460959),
  (`RhoFloor.Track110.benchmark_powers, 375, 6561995030482349860, 11934085323082729748, 5717409781033188847),
  (`RhoFloor.Track110.clear_divergence, 223, 2919631715526400130, 3804473845743142906, 17695965693660316088),
  (`RhoFloor.Track110.bracket_root, 371, 1183284614077004291, 15100545431909099090, 17983027649251114012),
  (`RhoFloor.Track110.optimal_brackets, 203, 9438039285193668094, 6351095832504046443, 8330498625552013861),
  (`RhoFloor.Track110.optimal_holder, 285, 16110722848375754314, 3908451490770820185, 13569084044213018787),
  (`RhoFloor.Track110.rounding, 110, 1903288955650705727, 161874473117843104, 8468304142602729704),
  (`RhoFloor.Track110.powers, 326, 9394218119652668232, 6915177654602691227, 2030863264885383355),
  (`RhoFloor.Track110.forced_move, 159, 7083359896139344246, 9580090347803092582, 6410152536077047271),
  (`RhoFloor.Track110.split_prices, 376, 1575675708556751504, 14387836693365519245, 14986856795979649426),
  (`RhoFloor.Track110.support_choice, 120, 12866590702196038222, 8018144392083101299, 2785693839823707079),
  (`RhoFloor.Track110.interpolate, 131, 7104048759508316360, 2278859649972058742, 14356214588936080187),
  (`RhoFloor.Track110.unary_convex, 116, 2513612579160808542, 6945314183903067053, 14218092071368218088),
  (`RhoFloor.Track110.dual_line, 193, 12656468440359144700, 1820972942461301979, 14397787678213896805),
  (`RhoFloor.Track110.dispatch, 152, 3456636816365953683, 17130400525014992725, 7389112667056463856),
  (`RhoFloor.Track110.crossing, 140, 13013134878574994589, 10510990571560562729, 1995773867621689232),
  (`RhoFloor.Track110.tight_dispatch, 569, 10086493071768441388, 10821052849463031952, 5116892570905170132),
  (`RhoFloor.Track110.coding, 332, 11571838448432442380, 10469513872045878212, 15975550074026728458),
  (`RhoFloor.Track110.last_count, 162, 1531939741560677889, 16715251868403525271, 7793526167082108454),
  (`RhoFloor.Track110.coding_mean, 238, 15020938457225354003, 13592999626123387052, 3929053460226980725),
  (`RhoFloor.Track110.separate_bill, 171, 11646127161405580238, 13315308214101235716, 17640225416124556333),
  (`RhoFloor.Track110.grouped_bill, 242, 10370171909543898499, 8433790491170891721, 3291577108510224218),
  (`RhoFloor.Track110.selector, 105, 15694241332791980437, 14247598344115154176, 16117030808710635718),
  (`RhoFloor.Track110.avoid_mass, 173, 11012783498659568366, 4878140557773378058, 13561210609372825135),
  (`RhoFloor.Track110.hitting_set, 314, 459696240408810002, 1061210538157627715, 14006796515585440120),
  (`RhoFloor.Track110.product_test, 98, 4714913328496389208, 18305950786780376690, 4107924942899318598),
  (`RhoFloor.Track110.xor_bill, 124, 8969599742015480606, 6622881523879329421, 15544370276415573921),
  (`RhoFloor.Track110.tseitin, 112, 8939779396516803185, 1287288076958150546, 12527993984331099717),
  (`RhoFloor.Track110.lift_pair, 87, 6376566127748350965, 19227930215358594, 15318123028200387151),
  (`RhoFloor.Track110.full_adder, 239, 15062071017772006000, 5020381948489074713, 4884668139715250869),
  (`RhoFloor.Track110.column_bill, 201, 11002614581347192868, 10939328348889953512, 1695997734149952987),
  (`RhoFloor.Track110.threshold, 143, 5326719882949335031, 15814679601964969636, 11007889746795691091),
  (`RhoFloor.Track110.conditional_clock, 143, 14374975059059415988, 9137956555293086350, 1145198520177066719),
  (`RhoFloor.Track110.output_count, 182, 17301700902180972034, 4240141862309322091, 9618108882694418589),
  (`RhoFloor.Track110.choose_raw, 166, 5291059568511112023, 9006914059203718630, 15983449664004955638),
  (`RhoFloor.Track110.paired_work, 644, 16781354176371446431, 15046648772902407688, 4585466252239509460),
  (`RhoFloor.Track110.formal_instance, 454, 18177904777019727227, 17534270586669679761, 18241263856731459399),
  (`RhoFloor.Track110.impossible_mixed, 353, 5808608676660839649, 1188631623276724988, 10383798258773950672),
  (`RhoFloor.Track110.minimum_order, 387, 14628753226074934303, 3247987669864581717, 17564219930203596369),
  (`RhoFloor.Track110.sat_minimum, 243, 13383932962884604854, 8954864416916351096, 7462660389657566232),
  (`RhoFloor.Track110.pp_branches, 259, 10346885845047268555, 14393177512914118942, 14697524029193168695),
  (`RhoFloor.Track110.piece_bound, 578, 12581509694379236646, 12423308243364162541, 4926170535297970337),
  (`RhoFloor.Track110.disjoint_pairing, 427, 2740302513442615343, 8967976071858571396, 10014131105859163190),
  (`RhoFloor.Track110.density_one_cover, 634, 14206760383759884006, 6915945862856013791, 15904553920945083520),
  (`RhoFloor.Track110.empty_system, 178, 7147697140991291503, 3080091400305454698, 5533740066376359802),
  (`RhoFloor.Track110.cyclic_split, 159, 17803144371004927, 17457435350535243789, 15428137539100261459),
  (`RhoFloor.Track110.plane_exclusion, 121, 7893857046824107389, 14692654200392806715, 16928307492894224391),
  (`RhoFloor.Track110.forbidden_walsh, 202, 3598195049431823128, 10391037217761684979, 7987182488385354252),
  (`RhoFloor.Track110.empty_rank, 236, 12620553433985124870, 17967786550418648438, 1347075648044432623),
  (`RhoFloor.Track110.split_drop, 506, 12266502770984269329, 648970390723793707, 9781707197611573197),
  (`RhoFloor.Track110.cyclic_terminal, 256, 523021858391191223, 18018686975510723663, 8043967344853163056),
  (`RhoFloor.Track110.cyclic_clock, 287, 12897789336404357181, 11372386349632633727, 17458184343713046535),
  (`RhoFloor.Track110.binary_prefix, 144, 12653288309942669159, 3706081397062736609, 5624533877231071740),
  (`RhoFloor.Track110.cyclic_tree, 300, 15749568296649287981, 3702850980761546379, 8859548561520026700),
  (`RhoFloor.Track110.triple_test, 209, 2426897032652445938, 2014852905006860725, 107957348681082774),
  (`RhoFloor.Track110.description_bits, 138, 2361822211486308361, 2664750573539841749, 11549158218069753331),
  (`RhoFloor.Track110.description_count, 374, 13106663027023905177, 12946054271366023703, 580465562010469051),
  (`RhoFloor.Track110.cubic_obstruction, 138, 8526337889494300299, 2619413050704529262, 13182726867160742568),
  (`RhoFloor.Track110.high_work, 271, 15531796065854110788, 8556631718815875899, 4915216413597618053),
  (`RhoFloor.Track110.traversal, 494, 7340350263221329220, 11462198402791447155, 3139543104978754799),
  (`RhoFloor.Track110.low_charge, 367, 8315861585891647141, 12007390974742227704, 6352782116282365545),
  (`RhoFloor.Track110.shared_substitution, 371, 3669426263262267252, 11187166690248296719, 17292637943250813747),
  (`RhoFloor.Track110.low_characters, 443, 10816569698361160142, 10043456961138597284, 12544017275054688081),
  (`RhoFloor.Track110.pair_crossing, 380, 15847089961709541006, 5175535849650000441, 16382558595182104440),
  (`RhoFloor.Track110.boost, 126, 2864758827325926283, 1023197817972254703, 9579503661137769418),
  (`RhoFloor.Track110.ranks, 365, 6054746569117890258, 4891707737057200247, 7994966670346397445),
  (`RhoFloor.Track110.dependent_limit, 271, 7796029360483794919, 445971803545569998, 8514295730392733852),
  (`RhoFloor.Track110.later_unit, 161, 5891147084967400536, 7731585716040493154, 7190271900487259144),
  (`RhoFloor.Track110.condition_uniform, 220, 5662074372880253065, 5280895827906758966, 14022971516063390573),
  (`RhoFloor.Track110.append_uniform, 330, 12492290831119926349, 13471872630513713247, 13759662000866112204),
  (`RhoFloor.Track110.fair_row, 422, 8002056203269537323, 10153770673051057449, 18385068998198006990),
  (`RhoFloor.Track110.omit_checks, 443, 3288898462762292935, 6157899339886432026, 8184207872115091179),
  (`RhoFloor.Track110.unique_coefficients, 363, 13421935134517983016, 207135829323897128, 8149969658953942956),
  (`RhoFloor.Track110.affine_tests, 309, 1568393672032581063, 207802769631190024, 721559680451737983),
  (`RhoFloor.Track110.guess_phase, 293, 14846421391936598639, 450381590223458631, 11586710013635307355),
  (`RhoFloor.Track110.guess_count, 249, 7079648189671459396, 13614078668672478643, 1883147101332157018),
  (`RhoFloor.Track110.skip_free, 302, 9017054420171357773, 7659981759573480238, 3223986557214126271),
  (`RhoFloor.Track110.formal_fiber, 324, 2390992011566363517, 948684531369454758, 73012765758631658),
  (`RhoFloor.Track110.skip_example, 117, 3492239029382700701, 14768192014083638003, 6192092400508452918),
  (`RhoFloor.Track110.interpolate_sums, 248, 17655720280888495892, 10778275341325718163, 1132757017290199012),
  (`RhoFloor.Track110.holder_cost, 254, 4526058434802455329, 8873528045827521279, 13945611500674259989),
  (`RhoFloor.Track110.golden_powers, 174, 17557950301864486636, 18034019476551017348, 14102561205525602474),
  (`RhoFloor.Track110.golden_rate, 96, 11532758200032445880, 15395662430014086736, 10045585888882478120),
  (`RhoFloor.Track110.independent_moment, 268, 10896241629767302162, 13327565668912572521, 2667232988303837085),
  (`RhoFloor.Track110.rank_moment, 372, 10686384391052325803, 17248019446196657200, 16346775984150171730),
  (`RhoFloor.Track110.feasible_count, 295, 11937244722604951052, 13741897371787995058, 1348701778165937695),
  (`RhoFloor.Track110.merged_exceptions, 367, 15990616095872275562, 11686415764626765255, 12390649327576053091),
  (`RhoFloor.Track110.graph_table, 174, 17304204847859254296, 16231327966285192909, 10509883112543705413),
  (`RhoFloor.Track110.all_images, 170, 18036920529783917226, 14315275222000185446, 17662906153995949837),
  (`RhoFloor.Track110.line_return, 187, 16564590073362461849, 17877920666548801448, 10370800150878305381),
  (`RhoFloor.Track110.plane_return, 340, 16166102930633250777, 12122275763301091279, 2489391556518115957),
  (`RhoFloor.Track110.fixed_return, 213, 11546836224984899773, 6166741806995927877, 8107679066554022691),
  (`RhoFloor.Track110.short_code, 395, 18218889066607583705, 14663985256464734999, 14833076093483642807),
  (`RhoFloor.Track110.narrow, 292, 9104728783575268953, 11442390946959678331, 10340695101551588870),
  (`RhoFloor.Track110.long_discount, 142, 2036887479198466701, 16877246253687467984, 214569568354162508),
  (`RhoFloor.Track110.triangular_mass, 281, 7416665148136951458, 13058670823131483023, 16523861758673967352),
  (`RhoFloor.Track110.prefix_mass, 306, 8828287955421898696, 4752002640055519903, 13391083297232068593),
  (`RhoFloor.Track110.full_mass, 282, 5538955209091480412, 12747576121456004169, 7604773576127821602),
  (`RhoFloor.Track110.moment_powers, 131, 6428749906463062022, 3359400097388400498, 16584054718480121504),
  (`RhoFloor.Track110.moment_rates, 165, 12254905978135923044, 1121430797511421531, 3024052548812307802),
  (`RhoFloor.Track110.strict_slack, 238, 10920316083364523961, 11907204249423350900, 8922241610984087168),
  (`RhoFloor.Track110.moment_induction, 96, 12285905358128339554, 9876749731827651674, 17015449288985809981),
  (`RhoFloor.Track110.valid_moment, 416, 10230986346367477528, 18214555342147832226, 4067415541155837222),
  (`RhoFloor.Track110.delta_gate, 118, 8947733974937310865, 14372544005338720892, 17039901250750423980),
  (`RhoFloor.Track110.active_pin, 193, 9599411074245416556, 11858233162341109367, 14497117426326410907),
  (`RhoFloor.Track110.inactive_pin, 116, 6559045346575080774, 16328737645982005277, 4615343831441108690),
  (`RhoFloor.Track110.checked_trace, 504, 4676680924116339879, 1956958512528028456, 15180223579336053034),
  (`RhoFloor.Track110.guessed_characters, 455, 16789272025123535284, 4369155613081812087, 17495609033967434185),
  (`RhoFloor.Track110.shear, 189, 1749903516614105696, 13279130036503388958, 1114770385308676803),
  (`RhoFloor.Track110.orient_raw, 96, 295335591994487044, 9341369906741849985, 3190581011832785095),
  (`RhoFloor.Track110.critical_bijection, 336, 6682973314238144226, 6531151528132906324, 824055414448174357),
  (`RhoFloor.Track110.flip_subtract, 444, 12936703594955056987, 15677165736862064357, 1634782432187026235),
  (`RhoFloor.Track110.remove_even, 259, 10566072501188287243, 6504931779492400899, 5737097326033375990),
  (`RhoFloor.Track110.flip_bound, 289, 15455495128923975349, 9152368065379335612, 9328445811060207208),
  (`RhoFloor.Track110.parity_minimum, 227, 17167954674741704356, 10399876232481073965, 10873231014888483168),
  (`RhoFloor.Track110.pair_clauses, 110, 8598885244462607384, 17542270464188915280, 10964274607148008606),
  (`RhoFloor.Track110.parity_labels, 174, 15937962543786543484, 10456816642183908176, 4607793532603319632),
  (`RhoFloor.Track110.absorb, 203, 16627355892686256862, 18102260881211405903, 16530349288390493012),
  (`RhoFloor.Track110.return_binary, 203, 13312063621876636117, 10668065988591897315, 8508494829293780089),
  (`RhoFloor.Track110.return_unary, 177, 17505982506336125927, 7099339525282796586, 16569391996588302728),
  (`RhoFloor.Track110.restore, 149, 16241059002523200474, 1752440543105175284, 9577907693050592399),
  (`RhoFloor.Track110.even_six, 128, 571765798729764981, 10222878743801454616, 13688453203820536657),
  (`RhoFloor.Track110.five_unary, 146, 15172548894230316082, 16275979546159972054, 4248064049417209847),
  (`RhoFloor.Track110.radical_shift, 388, 16929837238865443641, 11628346781166994378, 8047133004269307421),
  (`RhoFloor.Track110.radical_rank, 340, 16106573097385011862, 5798364052213414885, 15220501545254386605),
  (`RhoFloor.Track110.frequency_test, 585, 15527916346128180266, 13325217700953907069, 6060620718168994337),
  (`RhoFloor.Track110.frequency_dimension, 454, 2281102155275561463, 11416589174525032346, 16704162771764221473),
  (`RhoFloor.Track110.three_rows, 305, 11579950323044664837, 6846118724168673998, 14433798672709321857),
  (`RhoFloor.Track110.reverse_step, 312, 11679261219261430121, 14905310096753445101, 6041293025031140801),
  (`RhoFloor.Track110.transpose_scan, 220, 1424240070159774388, 13086107143461834575, 6192971571415475597),
  (`RhoFloor.Track110.reverse_phase, 533, 10376739242327554563, 2187796624763796143, 6966189881940345212),
  (`RhoFloor.Track110.clause_gap, 611, 1308850291133745934, 17476677626611622724, 10616465666012437184),
  (`RhoFloor.Track110.route_shift, 666, 1973096472246191044, 8635934065101190326, 6062150390622229222),
  (`RhoFloor.Track110.travel_cons, 204, 5481577866800600830, 3468791281961075411, 16382866448540471861),
  (`RhoFloor.Track110.route_cost, 174, 1792888387032195249, 13715582261316930369, 7028437753856884718),
  (`RhoFloor.Track110.routed_clause, 318, 14477609439130272680, 17743368249207593414, 14807918989504993242),
  (`RhoFloor.Track110.honest_route, 126, 5125003432025245146, 17944607125479598915, 752568307389105100),
  (`RhoFloor.Track110.routed_sound, 339, 3715095611670408986, 15083267681642686456, 3029115852334996739),
  (`RhoFloor.Track110.routed_witness, 158, 13619966697906087173, 9262764715336793602, 1549539925524291964),
  (`RhoFloor.Track110.reverse_solution, 362, 9881748449240722431, 12630949978530380399, 8644669586230703664),
  (`RhoFloor.Track110.reverse_masks, 488, 4631324221545809723, 10859871175546705796, 16127532309275179447),
  (`RhoFloor.Track110.record_bound, 300, 12872334349726581740, 1026425292818729731, 2941780013903013419),
  (`RhoFloor.Track110.adaptive_splice, 929, 11534004147247222811, 3394067372255758859, 11543135961148818143),
  (`RhoFloor.Track110.splice_witness, 175, 5609890939542097550, 6487630964811998293, 1273499791747915561),
  (`RhoFloor.Track110.simultaneous_balance, 421, 12109770522036084452, 10748334395459903406, 16078667356249402107),
  (`RhoFloor.Track110.discount_add, 145, 5057393145726161211, 3061916289962904269, 12316063386403366851),
  (`RhoFloor.Track110.rounded_upper, 127, 6471468448562356021, 8991668560072761496, 2447266909050536923),
  (`RhoFloor.Track110.paid, 125, 741953996705051096, 6183675359874038286, 10595316712061841947),
  (`RhoFloor.Track110.rank_two_price, 134, 9592358361528701982, 3149483267618846183, 9515397958918940546),
  (`RhoFloor.Track110.rank_three_price, 142, 17582557716771021296, 14144121528718699430, 15162180285169696545),
  (`RhoFloor.Track110.fibonacci_price, 78, 14543738167013888084, 12152079139111609853, 18292527798010832089),
  (`RhoFloor.Track110.paid_tree, 285, 7434513715148631752, 15833405846375595867, 17853081859821751918),
  (`RhoFloor.Track110.cell_exact, 149, 12301478556340863513, 9673193467086220210, 17323147809694189795),
  (`RhoFloor.Track110.pair_sum, 821, 12719007636859779017, 14533415668164559885, 16347823373296115253),
  (`RhoFloor.Track110.triangular_substitution, 609, 12426516781998699768, 3033659671234638773, 2776339352552199695),
  (`RhoFloor.Track110.one_raw_form, 320, 16823293294286349856, 6042074379699723071, 18349436669694094177),
  (`RhoFloor.Track110.verifier_clock, 207, 14998906496650037620, 15696696344575992438, 13617808156777474002),
  (`RhoFloor.Track110.unary_gap, 207, 4061991696210275856, 16216244226014936648, 3261483960809959595),
  (`RhoFloor.Track110.hierarchy_transfer, 1169, 15748493403471056872, 9838169201918585235, 13596453034452269732),
  (`RhoFloor.Track110.binary_inverse, 207, 14393543538115566794, 14903458844300422062, 10841056146775190627),
  (`RhoFloor.Track110.unary_inverse, 182, 4473322014262130985, 926129415840157642, 8829305575479673239),
  (`RhoFloor.Track110.second_pass, 558, 6929987486062343592, 9053555413390129930, 4429594213445568725),
  (`RhoFloor.Track110.cyclic_example, 84, 10915210863236740610, 3294983655815445700, 17867303928466063293),
  (`RhoFloor.Track110.translated_example, 155, 985992141823669054, 4449940214732486470, 14931866127874356661),
  (`RhoFloor.Track110.sign_floor, 155, 6246352037703443429, 15350365900091978697, 3622899423533878909),
  (`RhoFloor.Track110.sign_rule, 219, 13661132055413089763, 18114765038429949333, 5993636545091434735),
  (`RhoFloor.Track110.optimum, 167, 17470494679563792133, 1330630168442590691, 17650803572736069352),
  (`RhoFloor.Track110.empty_or_subcube, 347, 11863732914637511006, 12310558088064343182, 10327888818629383416),
  (`RhoFloor.Track110.constant_one, 287, 9002883190866377785, 9122954486115899435, 4571259763466977309),
  (`RhoFloor.Track110.pins_realized, 166, 13407138058161146746, 13459533591283883672, 8566834967424797417),
  (`RhoFloor.Track110.free_cube, 165, 7442380834854421075, 2017106223039679389, 3639187837031492343),
  (`RhoFloor.Track110.unary_obstructions, 493, 4406075439924186610, 1451674577644423578, 15047657228850605287),
  (`RhoFloor.Track110.order_two, 291, 5266688640197339975, 2733685811612941476, 2726013522341931313),
  (`RhoFloor.Track110.one_query, 176, 5381370276741988295, 4448177444757527948, 17207747236668101863),
  (`RhoFloor.Track110.sat_score, 146, 6835953336099206330, 3792446976881644922, 12072053153275397106),
  (`RhoFloor.Track110.majority_padding, 138, 6657150816727878076, 6196269346388587776, 5675402979345455057),
  (`RhoFloor.Track110.gate_expansion, 198, 17757510348551701605, 10492257032450129266, 16985366416839191744),
  (`RhoFloor.Track110.affine_expansion, 556, 10904501934259607940, 12805419201442347285, 10215677197895427372),
  (`RhoFloor.Track110.system_walsh, 628, 2189838368222627112, 9051118752858203554, 7464620121854070030),
  (`RhoFloor.Track110.joint_rank, 556, 7395807218081467020, 2817836084075136989, 8250181025297148029),
  (`RhoFloor.Track110.fiber_cancellation, 437, 8818501433412256840, 15686272161503180744, 16036910996283595465),
  (`RhoFloor.Track110.scan_weight, 340, 13007406288265488754, 11847509830037990662, 14145846133511029425),
  (`RhoFloor.Track110.scan_dimension, 223, 17952598425228179241, 992851727670819540, 2002282140362254328),
  (`RhoFloor.Track110.weighted_masks, 254, 16563367579377488962, 16361261894796145731, 7461859415447434843),
  (`RhoFloor.Track110.raw_crossing, 158, 14519257441154518253, 8092217613819467422, 5506114861144415937),
  (`RhoFloor.Track110.iso_bound, 336, 9994745401090618257, 3457427807190032588, 1370390347145347690),
  (`RhoFloor.Track110.width_independent, 306, 10035027638329508931, 2972411225458220991, 2948941639888077379),
  (`RhoFloor.Track110.density_certificate, 68, 18043850204955642280, 2465208486662635408, 1122206952502834969),
  (`RhoFloor.Track110.density_three, 149, 2350658056083269248, 5168102443325154302, 4119891962729418257),
  (`RhoFloor.Track110.width64, 182, 8021030013592780472, 10145874513644930579, 8746623813976847710)]

-- The fresh runtime environment lacks printer extensions. Both passes check the
-- pairing above. During elaboration also reproduce the exact text with notation.
private def signatures (render : Bool) : Lean.MetaM Unit := Lean.withOptions
    (fun opts => ((opts.set `pp.maxSteps 500000).set `pp.deepTerms true).set `pp.explicit false) do
  let brief ← IO.FS.readFile "sketches/frontier_tracks/track110_seam23a_paired_mc_past_1n_toward_3n/BRIEF.md"
  let [_, stdout] := brief.splitOn "### Verbatim stdout\n\n```text\n"
    | throwError "Missing signature block"
  let [recorded, _] := stdout.splitOn "\n```"
    | throwError "Missing end of signature record"
  let info ← Lean.getConstInfo `RhoFloor.Track110.track110_master_capstone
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
  unless count == 200 && count == typePins.size && remaining.isEmpty do throwError "Incomplete signature comparison"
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

private def cap := `RhoFloor.Track110.track110_master_capstone
private def umbrella := `RhoFloor.Frontier.Track110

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
    | .inductInfo v =>
      -- Include only Lean's tagged eliminators for this reachable family.
      for aux in #[mkRecOnName n, mkCasesOnName n, mkCasesOnName (mkBelowName n)] do
        if pool.contains aux && isAuxRecursor env aux && (declRangeExt.find? env aux).isNone then
          todo := todo.push aux
      todo := todo ++ v.ctors.toArray
    | .defnInfo v => todo := todo ++ v.value.getUsedConstants
    | .opaqueInfo v => todo := todo ++ v.value.getUsedConstants
    | .thmInfo v => todo := todo ++ v.value.getUsedConstants
    | .recInfo v =>
      for r in v.rules do todo := todo ++ r.rhs.getUsedConstants
    | _ => pure ()
  let mut count := 0
  for n in pool do
    if let some (.opaqueInfo _) := consts.find? n then
      throw (IO.userError s!"Opaque declaration {n}")
    match consts.find? n with | some (.defnInfo _) | some (.opaqueInfo _) => pure () | _ => continue
    unless seen.contains n do throw (IO.userError s!"Unreachable definition {n}")
    count := count + 1
  unless count > 0 do throw (IO.userError s!"No kernel definitions for {root}")
  IO.println s!"PASS {count} kernel definitions reachable from {root}"

private def moduleSizes : Array (Name × Array Nat) := #[
  (`RhoFloor.Frontier.Track110, #[1,0,1,1,0,1,0]),
  (`RhoFloor.Frontier.Track110Assembly, #[7,5,12,7,0,7,4]),
  (`RhoFloor.Frontier.Track110Base, #[4,1,5,4,0,4,1]),
  (`RhoFloor.Frontier.Track110Benchmark, #[9,2,11,5,0,7,2]),
  (`RhoFloor.Frontier.Track110Clock, #[21,6,27,11,0,17,6]),
  (`RhoFloor.Frontier.Track110Coding, #[6,6,12,3,0,4,6]),
  (`RhoFloor.Frontier.Track110Compiler, #[15,9,24,13,0,14,9]),
  (`RhoFloor.Frontier.Track110Connections, #[9,0,9,8,0,9,0]),
  (`RhoFloor.Frontier.Track110Cover, #[4,8,12,3,0,4,8]),
  (`RhoFloor.Frontier.Track110Cyclic, #[10,2,12,10,0,10,2]),
  (`RhoFloor.Frontier.Track110Descriptions, #[5,2,7,4,0,4,2]),
  (`RhoFloor.Frontier.Track110Dispatch, #[7,3,10,7,0,7,3]),
  (`RhoFloor.Frontier.Track110Filtration, #[23,7,30,7,0,8,7]),
  (`RhoFloor.Frontier.Track110Guess, #[12,1,13,7,0,10,1]),
  (`RhoFloor.Frontier.Track110Holder, #[10,9,19,7,0,9,9]),
  (`RhoFloor.Frontier.Track110Images, #[9,7,16,6,0,6,7]),
  (`RhoFloor.Frontier.Track110Isolation, #[9,8,17,3,0,5,8]),
  (`RhoFloor.Frontier.Track110Mass, #[6,0,6,3,0,5,0]),
  (`RhoFloor.Frontier.Track110Moment, #[29,1,30,5,0,10,1]),
  (`RhoFloor.Frontier.Track110Pair, #[7,2,9,7,0,7,2]),
  (`RhoFloor.Frontier.Track110Parity, #[8,9,17,7,0,7,9]),
  (`RhoFloor.Frontier.Track110Return, #[16,20,36,10,0,12,20]),
  (`RhoFloor.Frontier.Track110Reverse, #[10,4,14,4,0,6,4]),
  (`RhoFloor.Frontier.Track110Routing, #[13,3,16,8,0,10,3]),
  (`RhoFloor.Frontier.Track110Scan, #[4,1,5,2,0,3,1]),
  (`RhoFloor.Frontier.Track110Splice, #[12,3,15,4,0,8,3]),
  (`RhoFloor.Frontier.Track110Splits, #[11,3,14,7,0,10,3]),
  (`RhoFloor.Frontier.Track110Trace, #[6,4,10,4,0,4,4]),
  (`RhoFloor.Frontier.Track110Transfer, #[7,0,7,3,0,4,0]),
  (`RhoFloor.Frontier.Track110Transform, #[5,4,9,5,0,5,4]),
  (`RhoFloor.Frontier.Track110Unary, #[19,7,26,12,0,14,7]),
  (`RhoFloor.Frontier.Track110Walsh, #[10,7,17,5,0,7,7]),
  (`RhoFloor.Frontier.Track110Weights, #[21,2,23,4,0,7,2]),
  (`RhoFloor.Frontier.Track110Width, #[6,3,9,5,0,6,3])]

private def audit (mods : Array Name) : MetaM Unit := do
  signatures false
  let env := (← getEnv).setExporting false
  let mut entries := 0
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
      if let .opaqueInfo _ := ci then throwError "Opaque declaration {n}"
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
    entries := entries + total
    hidden := hidden + num
    hiddenThms := hiddenThms + priv
    helpers := helpers + gen
    IO.println s!"{m} {total-num} {num} {total} {pub} {priv} {pub+gen} {hiddenInfo}"
  unless entries == 500 && distinctNames.size == 500 do throwError "Kernel inventory changed"
  -- Name.isPrefixOf includes equality. Check the namespace independently of module ownership.
  let mut roots : Array Name := #[]
  for (n, _) in consts do
    if (`RhoFloor.Track110).isPrefixOf (Lean.privateToUserName n) then
      unless distinctNames.contains n do throwError "Outside module inventory {n}"
      roots := roots.push n
  unless roots.size == 500 do throwError "Namespace inventory changed"
  IO.println s!"PASS {roots.size}/{distinctNames.size} namespace declarations, 0 outsiders"
  unless capSeen && expected.size == 200 do throwError "Unexpected component count"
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

private def moduleList : IO (Array Name) := do
  Lean.initSearchPath (← Lean.findSysroot)
  let mut mods := #[]
  for entry in ← System.FilePath.readDir "RhoFloor/Frontier" do
    if entry.fileName.startsWith "Track110" && entry.fileName.endsWith ".lean" then
      mods := mods.push (Name.str `RhoFloor.Frontier (entry.fileName.dropEnd 5).toString)
  mods := mods.qsort fun a b => a.toString < b.toString
  return mods

def main : IO Unit := do
  let path : String := by_elab return Lean.mkStrLit (← Lean.getFileName)
  unless (← IO.FS.readFile path) == checkedSource do throw (IO.userError "Audit text changed")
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
  let entries := env.checked.get.constants.map₂.toList
  for (n, ci) in entries do
    if let .opaqueInfo _ := ci then throwError "Opaque local declaration {n}"
  unless source == checkedSource do throwError "Audit text changed"
  liftTermElabM do
    signatures true
    leaves (Std.HashSet.ofArray (typePins.map Prod.fst))
  let locals := entries.map Prod.fst
  usedDefinitions env (Std.HashSet.ofList locals) `main
  let mods ← moduleList
  let _ ← (audit mods).toIO { fileName := "Audit.lean", fileMap := default } { env := env }
