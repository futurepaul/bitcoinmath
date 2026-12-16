import Lean
import RhoFloor.Frontier.Track102

-- Audit traversal and dual signature checks adapted from Tracks 97 and 101.
-- Ordered direct components. Pins include the rendered length, ordinary text,
-- fully explicit text and the complete constructor representation of the type.
private def typePins : Array (Lean.Name × Nat × UInt64 × UInt64 × UInt64) := #[
  (`RhoFloor.Track102.cut_bound, 383, 10293927562123407572, 12302043236898486567, 9405337637580279122),
  (`RhoFloor.Track102.kernel_cut, 514, 14651080381676994881, 7874775475787302495, 16173235966835336191),
  (`RhoFloor.Track102.quad_change, 330, 2789154167169466416, 2183912448057665908, 166618443035032595),
  (`RhoFloor.Track102.collision_cut, 716, 16122920913675798698, 2257349521531380842, 7675919347881448782),
  (`RhoFloor.Track102.quadratic_lookup, 914, 3715433621181282085, 2063132420556034856, 2797063102592430631),
  (`RhoFloor.Track102.star_price, 506, 3301697969915178745, 16565755951347080234, 12984747685435885476),
  (`RhoFloor.Track102.line_cases, 234, 4663023309544115137, 8790321605518679569, 4724361911227729004),
  (`RhoFloor.Track102.polar_growth, 456, 12037321792680631437, 15274630991184066135, 1993472848923682292),
  (`RhoFloor.Track102.invariant_flat, 575, 1850425550802525968, 7966321804895664742, 5721025586796145774),
  (`RhoFloor.Track102.adaptive_collision, 923, 8000495759223684143, 9684190489989557873, 12203507263392894860),
  (`RhoFloor.Track102.terminal_price, 817, 14397247374280982600, 4121851712362101128, 14391941185354752317),
  (`RhoFloor.Track102.terminal_charge, 250, 11639139806687720695, 12761526820774316655, 12007276808654379177),
  (`RhoFloor.Track102.extension_model, 148, 13053208232469670708, 10080148309541327303, 6247168686078090069),
  (`RhoFloor.Track102.normalized_edge, 403, 10500010292864537145, 6805514071017748745, 17633022909465636800),
  (`RhoFloor.Track102.padded_clock, 241, 11894373818141227797, 16429031437236300219, 1940892294007625573),
  (`RhoFloor.Track102.prefix_cell, 549, 5757555306391095461, 15555291617788109646, 2597862897298862119),
  (`RhoFloor.Track102.adaptive_tables, 978, 5034937384991549070, 15109217288458747878, 2311947155781400288),
  (`RhoFloor.Track102.cubic_circuit, 139, 8176312377016751174, 16413469404333799405, 16145403659255021849),
  (`RhoFloor.Track102.distinct_support, 393, 17688645670553488905, 3468910881059181711, 11443430465502569313),
  (`RhoFloor.Track102.bent_failure, 345, 13104870906878679298, 14580400817282100962, 16874177805294816311),
  (`RhoFloor.Track102.deficient_image, 290, 1733714687091775172, 11489055481014216641, 7776729793706850302),
  (`RhoFloor.Track102.polynomial_simulation, 315, 12443596992558083392, 9870520016142562760, 7081227090213135438),
  (`RhoFloor.Track102.simulation_gap, 160, 9189730686606079613, 6408858629506820651, 5704475725771606805),
  (`RhoFloor.Track102.code_volume, 130, 4231868400721260882, 18153641496509526207, 12006628168190849236),
  (`RhoFloor.Track102.distance_union, 443, 4393214862092260885, 14663440007748910737, 11005752066144718648),
  (`RhoFloor.Track102.changed_anchor, 405, 5416062897501997225, 15441524950589222230, 529710691601553412),
  (`RhoFloor.Track102.active_variation, 152, 7424668192972036801, 17023296220957397624, 10766640542139531527),
  (`RhoFloor.Track102.variation_rank, 548, 13398078352906910250, 5148502375177499931, 5613732606064795808),
  (`RhoFloor.Track102.difference_failures, 292, 926732354616901841, 1162508745531742737, 8402106681606249828),
  (`RhoFloor.Track102.bank_bill, 286, 177678549916950757, 17976023809221654487, 2291645037783785907),
  (`RhoFloor.Track102.system_error, 315, 10681518372493296341, 2289540583814203934, 7553521819659162400),
  (`RhoFloor.Track102.xor_systems, 963, 5167331792948834732, 838589907035862868, 9739074611909013353),
  (`RhoFloor.Track102.slice_tolerance, 118, 7829695046022371803, 2695331688121134680, 13397761393224731259),
  (`RhoFloor.Track102.noncoverage_distance, 497, 13078496175829711823, 12396092588362431075, 6630911756166115281),
  (`RhoFloor.Track102.enumeration_margin, 197, 17618908098304839030, 18255005597106644609, 893826978823270224),
  (`RhoFloor.Track102.transcript_model, 87, 10123647485670421760, 14112755130448126433, 13807377103330332895),
  (`RhoFloor.Track102.pair_model, 433, 2589214640325478300, 10578340017162260384, 16960592405261906545),
  (`RhoFloor.Track102.slice_saving, 343, 13137041993673620560, 14252671947543587286, 1486739670372033067),
  (`RhoFloor.Track102.adaptive_cover, 414, 14878734897488608716, 15661466364349522485, 13839832691608032813),
  (`RhoFloor.Track102.coefficient_count, 224, 11398276728643713373, 14859012849808565948, 17453875128816844500),
  (`RhoFloor.Track102.binomial_tail, 162, 9119313975999012476, 5939415237369005848, 7691408520427808274),
  (`RhoFloor.Track102.capacity_slack, 175, 13246518075247522451, 2269391396792985166, 13867022730855377220),
  (`RhoFloor.Track102.logarithmic_redundancy, 248, 7954174082516573496, 13826824343648335335, 8812363423231980031),
  (`RhoFloor.Track102.capacity_example, 117, 10352520589403176378, 577572821716563207, 16885650062167894585),
  (`RhoFloor.Track102.chart_mean, 480, 1980532635273982356, 5241595755420092871, 9805072902751139826),
  (`RhoFloor.Track102.chart_round, 189, 10354721455257697784, 10318457997211148293, 14705514556874743853),
  (`RhoFloor.Track102.shear_model, 249, 17849242159829622817, 7648515262274198478, 11117526264512357804),
  (`RhoFloor.Track102.all_bits_degree, 110, 13541763484705675760, 17868006711882926963, 18444727742729688300),
  (`RhoFloor.Track102.all_bits_system, 120, 11726442489391664726, 7488699121152842260, 11532181252629890848),
  (`RhoFloor.Track102.affine_operands, 461, 2191557342369496628, 10728682827067870466, 7213246144532057738),
  (`RhoFloor.Track102.circuit_cuts, 224, 7057523099706778257, 2777245356162199181, 1181526711921397752),
  (`RhoFloor.Track102.circuit_lower, 228, 6704882519550931147, 2007811508052173354, 16800672689874625440),
  (`RhoFloor.Track102.sharp_infimum, 493, 12091718052133606980, 17712409768422465021, 6584221211040958169),
  (`RhoFloor.Track102.pad_schedule, 190, 10692311555441616052, 9841790902152633543, 3276998139872601017),
  (`RhoFloor.Track102.endpoint_stability, 342, 17969277098786929136, 14579212659865725869, 2236395735014789938),
  (`RhoFloor.Track102.near_perfect, 375, 2996369623721742687, 588213366139096880, 596032175539189680),
  (`RhoFloor.Track102.aggregate_accuracy, 279, 17227158049893359947, 2595740689430401221, 13282076027889377234),
  (`RhoFloor.Track102.separation, 130, 9830547110597533274, 7938296678033278957, 4534535827117247124),
  (`RhoFloor.Track102.one_sided, 790, 8097016241314323798, 12767771809193327007, 17733158233229953401),
  (`RhoFloor.Track102.contract_example, 347, 10440565984349332467, 15561890553811768103, 14635764935106729189),
  (`RhoFloor.Track102.public_comparator, 293, 4451451682100579334, 12655488711738239982, 8820220880129443875),
  (`RhoFloor.Track102.tag_bill, 149, 1860690231977177440, 11732730896888646277, 8082454682554497413),
  (`RhoFloor.Track102.strict_decoder, 264, 17010648575747743263, 2505866824033390480, 2366034608431054292),
  (`RhoFloor.Track102.row_complement, 328, 3942093408608922116, 4177608354868629360, 3793136629038600689),
  (`RhoFloor.Track102.fixed_key_balance, 411, 5352971659193773677, 1646000727983682045, 8297976216115981542),
  (`RhoFloor.Track102.hash_collision, 384, 2030744761125163457, 4146446963517277204, 15109220592427558861),
  (`RhoFloor.Track102.affine_four, 333, 8002759932286307835, 1307574299445595780, 12046946885608199251),
  (`RhoFloor.Track102.transcript_image, 381, 13581290301621360397, 6164815131944121070, 1922682014313712895),
  (`RhoFloor.Track102.image_fraction, 204, 12671506370735739158, 14831047545387239841, 9480486226057861218),
  (`RhoFloor.Track102.security_limit, 278, 6605009077234649654, 15609050593162530054, 3283895169112194436),
  (`RhoFloor.Track102.prf_infimum, 263, 10947730506457950636, 8355259586469748769, 17133125909045013511),
  (`RhoFloor.Track102.prg_infimum, 530, 14822302463198826802, 4444028742565251514, 10398762109785396906),
  (`RhoFloor.Track102.degree_base, 159, 13097028838319058231, 2163188589073905579, 5459461475134349322),
  (`RhoFloor.Track102.degree_step, 221, 7734270164575309121, 16035407163769199938, 1809815703626047742),
  (`RhoFloor.Track102.degree_sum, 222, 3499820387330821039, 14625873196089152482, 3487476530586943366),
  (`RhoFloor.Track102.degree_shift, 202, 650981483521387571, 13302927291781119560, 3447190613838013214),
  (`RhoFloor.Track102.degree_scale, 217, 1644079294233027788, 4689541274549555910, 16355736474272247593),
  (`RhoFloor.Track102.degree_product, 234, 5349537478374940781, 9567086865191234812, 18096167877112299165),
  (`RhoFloor.Track102.quad_coordinate, 297, 179483654396867883, 672258065202906839, 13544325668611538997),
  (`RhoFloor.Track102.degree_const, 148, 1048591065480403310, 8600375865314230284, 14453929769837515452),
  (`RhoFloor.Track102.system_degree, 255, 8131025006190890897, 12130934592683463458, 3835142630342276433),
  (`RhoFloor.Track102.cube_parity, 275, 7369999954633591391, 7969286885714748346, 6202735856283410795),
  (`RhoFloor.Track102.second_solution, 386, 8653614866792169870, 15612143771626019763, 14031726056704062009),
  (`RhoFloor.Track102.ordered_count, 269, 7756664786370799400, 965079286748382014, 13748870826220896888),
  (`RhoFloor.Track102.directional_count, 673, 6367876928801145387, 16162839711656078851, 17034548925851793629),
  (`RhoFloor.Track102.weighted_collisions, 737, 14205829226959115928, 532011176546261558, 1237801041800485944),
  (`RhoFloor.Track102.cubic_star, 80, 10335455161116762927, 14212508379106595830, 13856881829524274131),
  (`RhoFloor.Track102.cubic_cost, 82, 4889277035046418543, 7090842611828563831, 1034903724580943934),
  (`RhoFloor.Track102.adaptive_model, 414, 14498046499117407684, 7581239057851899232, 8448897363747187915),
  (`RhoFloor.Track102.nonlinear_extension, 180, 2008320094687902068, 11505768254672800486, 17235461959615321256),
  (`RhoFloor.Track102.noncoverage_model, 151, 11623981378148956146, 444552862194875755, 11528810391911462672),
  (`RhoFloor.Track102.balance_model, 75, 14619025101720875143, 9970039664475004590, 2934811227679370741),
  (`RhoFloor.Track102.bucket_energy, 312, 13639957082782258002, 3829196318144847998, 5098745291667322408),
  (`RhoFloor.Track102.hash_l2, 409, 38781036440707333, 4434911142082752701, 3878997265826405425),
  (`RhoFloor.Track102.hash_tv, 391, 9161214053509384392, 8608123979290210562, 17415921043621968493),
  (`RhoFloor.Track102.aik_parameters, 208, 15804534175651021034, 9617720357608901948, 5199505236534616574),
  (`RhoFloor.Track102.typical_entropy, 107, 5680855475889568692, 2278831727737938575, 14425226501093558511),
  (`RhoFloor.Track102.noise_tail, 312, 11185029623992134369, 1563966299026565668, 4367826770210180073),
  (`RhoFloor.Track102.aik_distance, 496, 1304336217283050399, 6945991423458803616, 5034782553871410465),
  (`RhoFloor.Track102.fix_matrix, 413, 15487135216179587402, 12623353442871188535, 15819198891584755943),
  (`RhoFloor.Track102.five_bill, 306, 17366321122833099157, 16713418556402601187, 4916083610671596364),
  (`RhoFloor.Track102.spanning_graph, 301, 5572533047104473133, 1396592463433334451, 17783064887347163396),
  (`RhoFloor.Track102.factor_one_plus_d, 342, 15392430652083645065, 10312023895039743825, 15326102509226918013),
  (`RhoFloor.Track102.square_colors, 259, 15887542285038884324, 975538526095436122, 1441988939200901999),
  (`RhoFloor.Track102.five_no_two, 329, 8858864797182020201, 5615383236232561922, 2137982645998841243),
  (`RhoFloor.Track102.phase_add, 138, 3652111719588212969, 13854847164465006597, 15631130872953776886),
  (`RhoFloor.Track102.linear_character, 242, 2259652599627289869, 9516776574081604673, 6269901457499868753),
  (`RhoFloor.Track102.bilinear_bias, 285, 7485901448838197889, 15732740959840664099, 5265845952886510719),
  (`RhoFloor.Track102.fourier_indicator, 318, 15781660749497071840, 3321455596030702350, 3980632613636026466),
  (`RhoFloor.Track102.low_rank_count, 230, 4534887007081545898, 3886731690973751405, 11316071496511199553),
  (`RhoFloor.Track102.fourier_split, 283, 15963150849752450927, 8761096605661832173, 2178141528279329001),
  (`RhoFloor.Track102.product_readout, 366, 17948876651711347411, 5688640119671387919, 5714553522377584032),
  (`RhoFloor.Track102.triple_readout, 409, 14440107331160536338, 8477585239942155083, 9176619697938262712),
  (`RhoFloor.Track102.endpoint_selector, 102, 18222471837346976395, 14320072692698180881, 14348625679492938191),
  (`RhoFloor.Track102.all_flats, 677, 5219583206345873230, 17750539951154868710, 49660536015270872),
  (`RhoFloor.Track102.fourier_example, 228, 6015400914328033961, 2159856935260161311, 12551068398193873739),
  (`RhoFloor.Track102.leading_union, 231, 9073982683777519074, 4561714353594495216, 4540274789208675352),
  (`RhoFloor.Track102.leading_coefficient, 311, 2989872546745166513, 9862117518054580867, 16592511920012992264),
  (`RhoFloor.Track102.deficiency_mono, 212, 2919109725691431513, 9457732033401247318, 8756778969770440280),
  (`RhoFloor.Track102.overlapping_candidates, 127, 8348689405176074362, 14932570018734854736, 2611244729375756199),
  (`RhoFloor.Track102.distinct_extensions, 247, 9626292741676929405, 9182945935636087452, 1333595669072361614),
  (`RhoFloor.Track102.deficient_failure, 277, 14077174417103162179, 9004323704840170525, 4080370622899268356),
  (`RhoFloor.Track102.union_count, 351, 7721614933264867604, 14843572125091155512, 15513309806669720641),
  (`RhoFloor.Track102.pivot_growth, 408, 16573514186829981170, 10443936129079288181, 13623479415322560587),
  (`RhoFloor.Track102.selector_span, 346, 17312350288078939140, 12499135644176123177, 2018522794680276756),
  (`RhoFloor.Track102.growth_example, 189, 17453018341497896281, 16825231331138573148, 6584050540793754741),
  (`RhoFloor.Track102.tensor_mean, 222, 7631141843384138127, 3388095030191839284, 2089310912810917993),
  (`RhoFloor.Track102.convex_error, 203, 2888396963098310857, 2437825209922591889, 170529250245542594),
  (`RhoFloor.Track102.averaged_error, 211, 10770680810864863774, 16753649658933609652, 564125810821408574),
  (`RhoFloor.Track102.pointwise_lifting, 838, 3676837825363681746, 13652300061128018480, 3514710379822546315),
  (`RhoFloor.Track102.fair_masks, 297, 1975692883131525759, 4299039745520587052, 5802517329797591005),
  (`RhoFloor.Track102.zero_test_degree, 409, 18353339247174728069, 14898748293680410622, 1689334249107786436),
  (`RhoFloor.Track102.xor_union, 338, 15839231972022248727, 13682781383996840201, 4514247971785694768),
  (`RhoFloor.Track102.slice_cost, 121, 5562044908520590210, 7964127223954424945, 8330323031703583147),
  (`RhoFloor.Track102.quasipoly_transfer, 763, 4409813560216875918, 13951023247911025463, 177587021233649211),
  (`RhoFloor.Track102.power_bias, 297, 11902793893905450893, 5039509874733604347, 13921078462197183900),
  (`RhoFloor.Track102.xor_error, 507, 12529804890701012800, 3093223163275454351, 7727633831146062957),
  (`RhoFloor.Track102.subexponential, 126, 3246277050357991111, 7733329761498655490, 303623321320315984),
  (`RhoFloor.Track102.preserve_pair, 537, 5214615682501985193, 7453972649143864513, 18392487868736889108),
  (`RhoFloor.Track102.pin_prefix, 658, 18264070365826552306, 6394909291072247215, 3489550943099222576),
  (`RhoFloor.Track102.directional_lower, 397, 11099992320189415743, 11013143660192005273, 11408690186251356761),
  (`RhoFloor.Track102.sharp_lower, 225, 15046609690079753451, 11614105890138239617, 6295115096187546837),
  (`RhoFloor.Track102.polar_range, 453, 7044273541215471215, 2578816232737523063, 13647774359366323110),
  (`RhoFloor.Track102.pair_basis, 418, 13478839931184377766, 12855263860725373760, 5601678803498160663),
  (`RhoFloor.Track102.p5_exact, 768, 16560178040141705505, 6453007551748385800, 3497431115852970603),
  (`RhoFloor.Track102.dense_mq, 586, 8154612700382997428, 4131896139302743382, 11629720763681524002),
  (`RhoFloor.Track102.cube_permutation, 168, 1260591016128753044, 4431568440534322472, 9485764077124205809),
  (`RhoFloor.Track102.mimc_layer, 408, 12612356067762726021, 15963989321762694453, 786490284855173636),
  (`RhoFloor.Track102.schedule_checks, 285, 437923045257620170, 11459674206380495091, 11965431651292734334),
  (`RhoFloor.Track102.rank_subadditive, 385, 6935115014701520140, 2397326519878003133, 14387008272997573565),
  (`RhoFloor.Track102.low_rank_coset, 573, 6984342123869919141, 2856605316958651133, 9502421381739937419),
  (`RhoFloor.Track102.triangular_inverse, 172, 1470211498738816251, 9160475933451996334, 12984821453197982454),
  (`RhoFloor.Track102.designated_edge, 100, 12787005265513656982, 4075790933240437026, 9803948636548766555),
  (`RhoFloor.Track102.pivot_rank, 393, 14623847514815883582, 6735893039257407210, 13464390768630799842),
  (`RhoFloor.Track102.restricted_products, 668, 6896554902134862291, 12333791949330260964, 6401137120834239046),
  (`RhoFloor.Track102.light_masks, 567, 6110618598557504239, 15687555611157266403, 3685188566290663723),
  (`RhoFloor.Track102.triple_collision, 595, 7035091920513132659, 10319668905586494420, 6987007414505776191),
  (`RhoFloor.Track102.triple_union, 501, 1765605173302231054, 14515494567171647855, 1486732657553852722),
  (`RhoFloor.Track102.rank_collision_example, 118, 6872155260137127184, 1446533305214088482, 10008135386410078441),
  (`RhoFloor.Track102.finite_mgf, 254, 9587612432422556589, 17059036558765858986, 10130062114083066680),
  (`RhoFloor.Track102.repeated_mgf, 265, 17988205993173939599, 12571113944061870176, 10034559989545221748),
  (`RhoFloor.Track102.hoeffding, 249, 15568191789073325842, 12016197900881192326, 15941944491693809758),
  (`RhoFloor.Track102.simultaneous, 341, 9780367872844005310, 12750497225161979189, 10881295080195966077),
  (`RhoFloor.Track102.risk_step, 370, 16919808644133386101, 2167461850802285127, 4502017635417185201),
  (`RhoFloor.Track102.adaptive_simulation, 295, 6293960044647702476, 11086032431780425788, 12028526266542438169),
  (`RhoFloor.Track102.barrier, 573, 3339866803023236113, 16345100020418955421, 9396309509314680864),
  (`RhoFloor.Track102.bent_cell, 169, 12863032804163465221, 1717957125632973311, 6763144239098440092),
  (`RhoFloor.Track102.bent_spectrum, 254, 13606847437963042710, 370218874311574237, 11134324081442287300),
  (`RhoFloor.Track102.bent_conditioned, 385, 1864295017660683570, 609153280662211018, 3208228984089472815),
  (`RhoFloor.Track102.third_difference, 231, 15187751483160553030, 16936790401755804615, 4851622004407401684),
  (`RhoFloor.Track102.cubic_average, 110, 11992315559102709852, 2541756183726590526, 10878903002477244676),
  (`RhoFloor.Track102.gowers_eighth, 354, 3668497325360201875, 8171371216638316032, 12940164574159110651),
  (`RhoFloor.Track102.modular_spectrum, 217, 12067593026349228585, 6940247623988215106, 7564900623536630909),
  (`RhoFloor.Track102.sign_add, 140, 2121234957683110659, 4265142971293156260, 6826184273231441894),
  (`RhoFloor.Track102.sign_unit, 121, 2634295760465815329, 7321543397577208127, 13830693959998329254),
  (`RhoFloor.Track102.dual_card, 267, 6403751045486109772, 11312348796088098322, 14303933419347264349),
  (`RhoFloor.Track102.transform_inverse, 297, 17343668702638560350, 9172798434047400858, 12583365863642376376),
  (`RhoFloor.Track102.parseval, 286, 12824781063876441344, 10854888398256981284, 11983841559093744562),
  (`RhoFloor.Track102.convolution, 385, 182591480023349502, 16669882617359977769, 2904156224889844069),
  (`RhoFloor.Track102.smooth_square, 455, 15907927503726327093, 13925278524768920723, 15857896454658324995),
  (`RhoFloor.Track102.support_bias, 369, 4237830550894938766, 10704838761026649014, 9296652363622698937),
  (`RhoFloor.Track102.pair_entry, 217, 4909268867632337664, 15815532502019215607, 3423513098400675992),
  (`RhoFloor.Track102.exceptional_cap, 415, 14832392995448669802, 16350612498115999204, 9361567726412362706),
  (`RhoFloor.Track102.wedge_seeding, 390, 112735051334407588, 4493555718030151350, 6084775873030425775),
  (`RhoFloor.Track102.wedge_example, 86, 4088334721533070007, 723490445478839829, 1768511308337747788),
  (`RhoFloor.Track102.pair_replace, 523, 266965976247831772, 9106501627141009902, 14228046279138581805),
  (`RhoFloor.Track102.pair_average, 674, 2380905280571023172, 18371052370613048764, 17145384249887712296),
  (`RhoFloor.Track102.smooth_mean, 251, 8995214033820418171, 14023366606883854693, 11902715759838472380),
  (`RhoFloor.Track102.jensen_step, 705, 9666169246499039880, 9626271689560007558, 8820088307118345167),
  (`RhoFloor.Track102.linear_fooling, 271, 16376919027197934567, 11925238308324965704, 17499514563226571245),
  (`RhoFloor.Track102.xor_recursion, 380, 9168885853517219535, 9532027046969140471, 6203368640574499825)]

-- The fresh runtime environment lacks printer extensions. Both passes check the
-- pairing above. During elaboration also reproduce the exact text with notation.
private def signatures (render : Bool) : Lean.MetaM Unit := Lean.withOptions
    (fun opts => ((opts.set `pp.maxSteps 500000).set `pp.deepTerms true).set `pp.explicit false) do
  let brief ← IO.FS.readFile "sketches/frontier_tracks/track102_seam20a_quad_lookup_direct_mean_and_crypto/BRIEF.md"
  let [_, stdout] := brief.splitOn "### Verbatim stdout\n\n```text\n"
    | throwError "Missing signature block"
  let [recorded, _] := stdout.splitOn "\n```"
    | throwError "Missing end of signature record"
  let info ← Lean.getConstInfo `RhoFloor.Track102.track102_master_capstone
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
  unless count == 191 && count == typePins.size && remaining.isEmpty do throwError "Incomplete signature comparison"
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

private def cap := `RhoFloor.Track102.track102_master_capstone
private def umbrella := `RhoFloor.Frontier.Track102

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
  (`RhoFloor.Frontier.Track102, #[1,0,1,1,0,1,0]),
  (`RhoFloor.Frontier.Track102Adaptive, #[15,10,25,13,0,14,10]),
  (`RhoFloor.Frontier.Track102Assembly, #[10,3,13,10,0,10,3]),
  (`RhoFloor.Frontier.Track102Bank, #[7,5,12,7,0,7,5]),
  (`RhoFloor.Frontier.Track102Bridge, #[9,2,11,9,0,9,2]),
  (`RhoFloor.Frontier.Track102Capacity, #[6,7,13,5,0,5,7]),
  (`RhoFloor.Frontier.Track102Charts, #[7,7,14,5,0,6,7]),
  (`RhoFloor.Frontier.Track102Circuit, #[8,6,14,4,0,5,6]),
  (`RhoFloor.Frontier.Track102Contract, #[18,9,27,10,0,14,9]),
  (`RhoFloor.Frontier.Track102Crypto, #[11,2,13,9,0,10,2]),
  (`RhoFloor.Frontier.Track102Degree, #[19,3,22,11,0,14,3]),
  (`RhoFloor.Frontier.Track102Errors, #[6,8,14,3,0,4,8]),
  (`RhoFloor.Frontier.Track102Examples, #[6,3,9,6,0,6,3]),
  (`RhoFloor.Frontier.Track102Extractor, #[13,11,24,8,0,11,11]),
  (`RhoFloor.Frontier.Track102Five, #[11,6,17,5,1,7,6]),
  (`RhoFloor.Frontier.Track102Fourier, #[13,6,19,11,0,12,6]),
  (`RhoFloor.Frontier.Track102Growth, #[14,11,25,10,0,11,11]),
  (`RhoFloor.Frontier.Track102Means, #[9,1,10,9,0,9,1]),
  (`RhoFloor.Frontier.Track102Power, #[3,1,4,3,0,3,1]),
  (`RhoFloor.Frontier.Track102Price, #[7,6,13,4,0,4,6]),
  (`RhoFloor.Frontier.Track102Products, #[9,9,18,7,0,8,9]),
  (`RhoFloor.Frontier.Track102Readout, #[10,6,16,10,0,10,6]),
  (`RhoFloor.Frontier.Track102Sampling, #[14,1,15,7,0,11,1]),
  (`RhoFloor.Frontier.Track102Shortcuts, #[19,4,23,7,0,12,4]),
  (`RhoFloor.Frontier.Track102Walsh, #[15,7,22,8,0,11,7]),
  (`RhoFloor.Frontier.Track102Wedge, #[11,10,21,4,2,10,10]),
  (`RhoFloor.Frontier.Track102Xor, #[9,8,17,6,0,8,8])]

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
  unless roots.size == 432 && distinctNames.size == 432 do throwError "Kernel inventory changed"
  unless capSeen && expected.size == 191 do throwError "Unexpected component count"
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
    if entry.fileName.startsWith "Track102" && entry.fileName.endsWith ".lean" then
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
