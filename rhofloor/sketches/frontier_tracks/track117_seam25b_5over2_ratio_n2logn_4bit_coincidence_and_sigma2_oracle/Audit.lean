import Lean
import RhoFloor.Frontier.Track117

-- Dependency traversal and final parser check adapted from Tracks 103, 108 and 111.
open Lean Meta Elab Command

run_cmd do
  if (← getFileMap).source.contains ("#ex" ++ "it") then
    throwError "Unexpected early exit"

private def umbrella := `RhoFloor.Frontier.Track117
private def cap := `RhoFloor.Track117.track117_master_capstone

private def inventory : Array (Name × Nat × Nat × UInt64) := #[
  (`RhoFloor.Frontier.Track117, 1, 0, 1020242312082014322),
  (`RhoFloor.Frontier.Track117Codes, 47, 16, 16388164390750967547),
  (`RhoFloor.Frontier.Track117Support, 18, 4, 14328236919518725041),
  (`RhoFloor.Frontier.Track117Five, 36, 8, 16877083017438504197),
  (`RhoFloor.Frontier.Track117Joint, 9, 1, 12927738222916260583),
  (`RhoFloor.Frontier.Track117Arms, 28, 9, 12422687214819504153),
  (`RhoFloor.Frontier.Track117ArmA, 16, 8, 7770497457338262671),
  (`RhoFloor.Frontier.Track117ArmB, 16, 8, 8541775863763578019),
  (`RhoFloor.Frontier.Track117ArmC, 16, 8, 15772489539799369370),
  (`RhoFloor.Frontier.Track117ArmD, 4, 2, 13183653345599102014),
  (`RhoFloor.Frontier.Track117ArmE, 4, 2, 5558892642538688864),
  (`RhoFloor.Frontier.Track117ArmF, 4, 2, 6497891756667286255),
  (`RhoFloor.Frontier.Track117SquaresA, 8, 6, 4014921810505883584),
  (`RhoFloor.Frontier.Track117SquaresB, 8, 6, 18294991474022585982),
  (`RhoFloor.Frontier.Track117SquaresC, 8, 6, 13709702404556843415),
  (`RhoFloor.Frontier.Track117SquaresD, 8, 6, 13206201493088737533),
  (`RhoFloor.Frontier.Track117Chains, 14, 8, 4373267456385341522),
  (`RhoFloor.Frontier.Track117Four, 33, 6, 4851071989010318939),
  (`RhoFloor.Frontier.Track117Cone, 20, 1, 17814729684166263049),
  (`RhoFloor.Frontier.Track117Transition, 30, 6, 9656995960847245160),
  (`RhoFloor.Frontier.Track117Orbits, 18, 7, 1747103664076740657),
  (`RhoFloor.Frontier.Track117Prediction, 15, 6, 8413482785794344441),
  (`RhoFloor.Frontier.Track117Books, 18, 9, 4512997169100255844),
  (`RhoFloor.Frontier.Track117Adaptive, 39, 12, 18195279226098249591),
  (`RhoFloor.Frontier.Track117Switching, 30, 13, 8597664845064813285),
  (`RhoFloor.Frontier.Track117Separation, 13, 4, 2745218756826860359),
  (`RhoFloor.Frontier.Track117Theta, 17, 0, 5464341796716473293),
  (`RhoFloor.Frontier.Track117ThetaA, 6, 3, 16789434673102247883),
  (`RhoFloor.Frontier.Track117ThetaB, 6, 3, 6159174651777225334),
  (`RhoFloor.Frontier.Track117ThetaC, 6, 3, 9695615682343254363),
  (`RhoFloor.Frontier.Track117ThetaD, 6, 3, 17254556010638963603),
  (`RhoFloor.Frontier.Track117ThetaE, 6, 3, 6685360125103923956),
  (`RhoFloor.Frontier.Track117ThetaF, 6, 3, 7172729778511235272),
  (`RhoFloor.Frontier.Track117ThetaG, 6, 3, 15700895144735929328),
  (`RhoFloor.Frontier.Track117ThetaH, 6, 3, 617749968000009),
  (`RhoFloor.Frontier.Track117ThetaI, 6, 3, 14382681894113442686),
  (`RhoFloor.Frontier.Track117ThetaJ, 6, 3, 4532502529733646385),
  (`RhoFloor.Frontier.Track117Centers, 32, 11, 9835306959596638996),
  (`RhoFloor.Frontier.Track117Minimum, 19, 1, 16500323191379201166)]

private def pins : Array (Name × UInt64 × UInt64 × UInt64) := #[
  (`RhoFloor.Track117.read_support, 3231783167210108096, 15448668008161465504, 1964687683),
  (`RhoFloor.Track117.odd_distance_one, 11947403444351112668, 2834004949818447138, 2679517661),
  (`RhoFloor.Track117.description_short, 12002162509089524173, 50118732437561976, 4034987533),
  (`RhoFloor.Track117.entropy_integer, 10847452738386797517, 14886817352684522354, 1969038906),
  (`RhoFloor.Track117.entropy_bound, 9588730608991239111, 11638985383780758155, 1542682175),
  (`RhoFloor.Track117.uniform_image, 18096150525172513528, 15342737133461644855, 3365641766),
  (`RhoFloor.Track117.bad_generators, 12035275406889939270, 16805856211327325399, 2630941588),
  (`RhoFloor.Track117.distance_even, 2232766889996391422, 3094163709359301613, 82335390),
  (`RhoFloor.Track117.identify, 1116834753379423244, 10126822619068139627, 3153593078),
  (`RhoFloor.Track117.systematic_diagonal, 11965062838597022178, 12755595467537048210, 3296536221),
  (`RhoFloor.Track117.erase_magnitude, 7004122943798548511, 16164142210209970289, 259188269),
  (`RhoFloor.Track117.support_encoding, 10628287506231486954, 10515772609834708610, 1883523734),
  (`RhoFloor.Track117.unrestricted_support_lower, 4089741985534564191, 9026215766818375358, 2576644307),
  (`RhoFloor.Track117.basis_certificate, 15973015821019025851, 13800844090502293878, 2194247789),
  (`RhoFloor.Track117.prefix_quantifiers, 7894609147785246584, 17055931539651098904, 3979716416),
  (`RhoFloor.Track117.block_cost, 2457172179107579642, 9041248164512514562, 18275189),
  (`RhoFloor.Track117.subset_extension, 7169839715323799024, 8402220239086060325, 274711988),
  (`RhoFloor.Track117.block_assembly, 7606529609987918391, 1439480838057070215, 901836246),
  (`RhoFloor.Track117.signed_table, 8682356656777948741, 9147628062270506661, 3384005939),
  (`RhoFloor.Track117.unit_table, 13997545681522623336, 93349586733941489, 1059743140),
  (`RhoFloor.Track117.exact_promise, 7404981792511402499, 201597662264712765, 2265795522),
  (`RhoFloor.Track117.all_cuts, 14332785966474442307, 8794770699470902249, 947907617),
  (`RhoFloor.Track117.cut_coverage, 420801242452768364, 11972693977655383318, 548072237),
  (`RhoFloor.Track117.incompatible, 13736556000632674607, 11008915731390101684, 4181541670),
  (`RhoFloor.Track117.connected_required, 6568695989312164342, 8417813287152146690, 1366181769),
  (`RhoFloor.Track117.binary_bridge_excluded, 10502669865400239073, 8640848239446737134, 2280295278),
  (`RhoFloor.Track117.connected_cost, 355861274490508459, 14792227077677305998, 3186790507),
  (`RhoFloor.Track117.cubic_cases, 16967806103283481670, 8652839982309522665, 3349156441),
  (`RhoFloor.Track117.returning_arm, 9486266864187358653, 5510112923527104272, 2780789422),
  (`RhoFloor.Track117.parallel_arms, 16287003171644420053, 3034028336633372658, 1534410842),
  (`RhoFloor.Track117.overlapping_triples, 1168678634700220819, 3000089454953194286, 3700942104),
  (`RhoFloor.Track117.ratio, 3764078526320935179, 14941700635021365040, 3689903175),
  (`RhoFloor.Track117.pair_design, 9177647961652966254, 6135621380579874537, 573395891),
  (`RhoFloor.Track117.linear_pair_budget, 10018785208301804626, 6404318260264505209, 3344202169),
  (`RhoFloor.Track117.xor_intersect, 2808827610068032800, 15182895146919846081, 4021881806),
  (`RhoFloor.Track117.one_component, 5107281919062259438, 10396205920319095030, 2050145630),
  (`RhoFloor.Track117.common_component, 16832996661935935330, 15147616956366226648, 483063365),
  (`RhoFloor.Track117.simultaneous_ci, 2273629934796231844, 13044376224439189386, 2417169863),
  (`RhoFloor.Track117.local_deletion, 16163531351018553859, 11515382230962897017, 1981754745),
  (`RhoFloor.Track117.arm_support, 12864233976596029789, 2717403085440176906, 1172012156),
  (`RhoFloor.Track117.mask_member, 9491428392632658826, 3334983861037760882, 1087817906),
  (`RhoFloor.Track117.arm0, 1871551585632407791, 17047841418556873448, 1745839425),
  (`RhoFloor.Track117.arm1, 884885983792099283, 5592019281544607887, 1854727958),
  (`RhoFloor.Track117.arm2, 4690317443596256683, 6920365872697170178, 950354977),
  (`RhoFloor.Track117.arm3, 14620488207609497136, 3551513018485794474, 4034358784),
  (`RhoFloor.Track117.arm4, 18074888436422235317, 13590491086675086761, 3530192054),
  (`RhoFloor.Track117.arm5, 10587125121522794234, 8208399066588186500, 3098007184),
  (`RhoFloor.Track117.arm6, 9125978699788716723, 18364889953642572067, 1354727287),
  (`RhoFloor.Track117.arm7, 6307360043611717585, 13035088857487856558, 2544777633),
  (`RhoFloor.Track117.arm8, 5297702367509571916, 2450472425753376956, 2010255557),
  (`RhoFloor.Track117.arm9, 16183464649186915356, 10696167959388652743, 4250686776),
  (`RhoFloor.Track117.arm10, 8486482715101785395, 18148104922926027750, 2458842703),
  (`RhoFloor.Track117.arm11, 7094859452617753319, 18028179268071246748, 1528909806),
  (`RhoFloor.Track117.arm12, 3248746597067473516, 15162310229999148578, 1683458818),
  (`RhoFloor.Track117.arm13, 11146277539922988977, 5762639280817457390, 2043958638),
  (`RhoFloor.Track117.arm14, 370234551771326412, 107094167417729637, 2106491636),
  (`RhoFloor.Track117.arm15, 16137318601812287917, 16602417164232971914, 2809280853),
  (`RhoFloor.Track117.arm16, 14234803850304818324, 1562068328781160095, 3375873808),
  (`RhoFloor.Track117.arm17, 11293310768918224505, 6965075710274048042, 401240612),
  (`RhoFloor.Track117.arm18, 13592383552987784833, 2920791740041727201, 2721008363),
  (`RhoFloor.Track117.arm19, 12572333977287891342, 10377357667843569880, 2479171971),
  (`RhoFloor.Track117.arm20, 8059071883598137822, 155528444515934631, 2694873672),
  (`RhoFloor.Track117.arm21, 1758807785913351781, 9726530850721136436, 3927367281),
  (`RhoFloor.Track117.arm22, 8279537014950532442, 1880012983037983616, 2214287782),
  (`RhoFloor.Track117.arm23, 7983320578126129140, 992898285694945756, 2759199246),
  (`RhoFloor.Track117.arm24, 13603550952171162419, 7899401194920016387, 3222329999),
  (`RhoFloor.Track117.arm25, 2540944739875072282, 11511178298593786769, 2951551051),
  (`RhoFloor.Track117.arm26, 246410681657124119, 16901259442756284035, 4202904295),
  (`RhoFloor.Track117.arm27, 15631589791331884856, 3364121517568831570, 61442048),
  (`RhoFloor.Track117.arm28, 18158312127418302392, 8242497740730062202, 2724282537),
  (`RhoFloor.Track117.arm29, 6384746202359491049, 10879261533312665286, 2223074564),
  (`RhoFloor.Track117.outside0, 6571843534302786804, 2090622337917828289, 37571477),
  (`RhoFloor.Track117.outside1, 17257932001629086751, 10885664251660788569, 1947886925),
  (`RhoFloor.Track117.outside2, 18095044355643107977, 3651509243897329353, 2105215398),
  (`RhoFloor.Track117.outside3, 9216461314902127183, 16427815323527840926, 2426104173),
  (`RhoFloor.Track117.outside4, 4788302157047131115, 22018341557331835, 2170564227),
  (`RhoFloor.Track117.outside5, 1011203764813403416, 3292187431179742754, 3253183965),
  (`RhoFloor.Track117.outside6, 565650968570344514, 2221220932021199864, 4262610658),
  (`RhoFloor.Track117.outside7, 2724212188127140144, 4862752689792315754, 1402265421),
  (`RhoFloor.Track117.three_search, 9765432455867616490, 5216194972308545300, 2161294567),
  (`RhoFloor.Track117.arm_classified, 10481561466984336367, 5670591076945977305, 3898643719),
  (`RhoFloor.Track117.four_consecutive, 10157448713927497483, 10070074443559222315, 1976018612),
  (`RhoFloor.Track117.no_outside_cycle, 9028566636077378063, 2637917058531184710, 1312090784),
  (`RhoFloor.Track117.six_rectangles, 17769632410389029743, 1322983115102314410, 1118680084),
  (`RhoFloor.Track117.two_hard_witnesses, 16764616906727514539, 1259377162613955561, 2082994574),
  (`RhoFloor.Track117.first_hard_cycle, 12194998652448755684, 12267890391231965223, 353501639),
  (`RhoFloor.Track117.small_census, 4973550694597466734, 16647424512262646225, 553691659),
  (`RhoFloor.Track117.table_count, 8917639518861217652, 9628794946069492763, 593131574),
  (`RhoFloor.Track117.four_volumes, 13648757352436324187, 4557986351464049912, 1006752961),
  (`RhoFloor.Track117.forced_reciprocal, 16135610177575096184, 3180402663877046878, 211731918),
  (`RhoFloor.Track117.log_obstruction, 17135094674626822467, 2561255573098169909, 1969067139),
  (`RhoFloor.Track117.shifted_equation, 2338055290251627892, 1616730281236827287, 4147899604),
  (`RhoFloor.Track117.elimination_row, 4748983260091073956, 6507655129785460146, 3414674348),
  (`RhoFloor.Track117.one_sign, 5448250734412668889, 16613950015982811617, 3155823630),
  (`RhoFloor.Track117.positive_shear, 14626113308574397449, 14263114473793669135, 4116551048),
  (`RhoFloor.Track117.shear_injective, 18298500109993357293, 11802738506933476919, 3468117553),
  (`RhoFloor.Track117.below_rational, 3557285791361511694, 16420802500053986427, 33641218),
  (`RhoFloor.Track117.positive_basis, 18393594856412913134, 985298662211729771, 2396849435),
  (`RhoFloor.Track117.final_cone, 14621342221179076940, 996166668490800386, 3393175380),
  (`RhoFloor.Track117.quadratic_basis, 16772382544719166973, 16722495982302107073, 1846155935),
  (`RhoFloor.Track117.cone_counterexample, 5848578936291973799, 12281869228721782958, 4222773909),
  (`RhoFloor.Track117.positive_transition, 10935947056625845368, 16227013192488353426, 3010256315),
  (`RhoFloor.Track117.simultaneous_projection, 15318291740399216403, 16097651047789563685, 3855834305),
  (`RhoFloor.Track117.terminal_exact, 3262928149439908146, 14973058722094360503, 3339384353),
  (`RhoFloor.Track117.rational_chain, 10331029811861352506, 14834363173662178007, 2532150277),
  (`RhoFloor.Track117.rational_simulation, 6916630356085324338, 9708121210302450434, 2688283124),
  (`RhoFloor.Track117.tower_coordinates, 656647778643494684, 17070862213118381954, 873112345),
  (`RhoFloor.Track117.forget_step, 14207317677758372072, 6521312199120570731, 1313188977),
  (`RhoFloor.Track117.orbit_inventory, 1117125819353779795, 3714116238214489074, 3848373565),
  (`RhoFloor.Track117.census, 2893221216791743337, 18237062132332209831, 2676983364),
  (`RhoFloor.Track117.orbit_count, 1990888021365306169, 812259980097305295, 311547883),
  (`RhoFloor.Track117.coincidence, 9709265665481522287, 8621642964541631738, 1243890107),
  (`RhoFloor.Track117.envelope_moment, 16926970607706169530, 13480526011799764701, 113781388),
  (`RhoFloor.Track117.thin_sides, 11167252352850809739, 12300593575911807317, 1566612805),
  (`RhoFloor.Track117.weak_side, 12623128952775715762, 777129113513922674, 272922379),
  (`RhoFloor.Track117.low_degree, 4448686004406121866, 13089355490990710494, 4213438132),
  (`RhoFloor.Track117.short_list, 6262782444400061297, 13850971518310279809, 627142655),
  (`RhoFloor.Track117.complement_certificate, 11077681204153602720, 17170404646063976850, 1817561656),
  (`RhoFloor.Track117.perfect_branch, 7859265610958062261, 7182847282178261122, 2006720106),
  (`RhoFloor.Track117.toggle_cancel, 4146483928335331885, 18214350635463298048, 3045790277),
  (`RhoFloor.Track117.missing_block, 7676641365019281664, 833564856443241854, 2738441174),
  (`RhoFloor.Track117.extend_books, 10920159046077601195, 10138395886791401167, 406569798),
  (`RhoFloor.Track117.advice_barrier, 2448459514508207119, 7365214186844134715, 4009601202),
  (`RhoFloor.Track117.gap_and_parity, 13284301110042572644, 17684276843500282466, 226722361),
  (`RhoFloor.Track117.coding_order, 2826535328839085182, 3784616404598737741, 3328011107),
  (`RhoFloor.Track117.unambiguous_oracle, 10871974800485341096, 14745392550231369249, 399355599),
  (`RhoFloor.Track117.inactive_product, 1399266662214084888, 11394641318185779478, 689332721),
  (`RhoFloor.Track117.question_budget, 1752121519531896077, 3308037202007930822, 3101244843),
  (`RhoFloor.Track117.path_answer, 8654670759940265006, 14936653992579198498, 2087940889),
  (`RhoFloor.Track117.history_eq, 8119953160851196266, 3903771626495687184, 2837687284),
  (`RhoFloor.Track117.adaptive_enumeration, 8987481773525571673, 6517468357874633332, 1844610011),
  (`RhoFloor.Track117.transcript_dnf, 16404385158066631684, 17192945766518056827, 1852640931),
  (`RhoFloor.Track117.raw_probability, 11382762222215069581, 15908936460930739238, 2892528369),
  (`RhoFloor.Track117.raw_union, 14032521931995186825, 11333847863011860881, 4040563047),
  (`RhoFloor.Track117.collision_decay, 472581706596477480, 9449797796308946478, 445809079),
  (`RhoFloor.Track117.transcript_product, 11467494562289845397, 14929789848467791784, 3204064503),
  (`RhoFloor.Track117.empty_row_coin, 7358412300405474817, 5191610860769151102, 338907405),
  (`RhoFloor.Track117.hide_singleton, 7778528495536192201, 13822478190807152643, 3365125884),
  (`RhoFloor.Track117.recover_first, 15388868442602608810, 9972770609290616301, 3603076096),
  (`RhoFloor.Track117.record_count, 798104469076359181, 1956471885304473674, 3667343275),
  (`RhoFloor.Track117.batch_range, 3245517623801952938, 17364432709905352405, 3267184700),
  (`RhoFloor.Track117.mass_ratio, 235147505964934957, 17579360004603444173, 2659258126),
  (`RhoFloor.Track117.compressed_mass, 16713465106947236668, 9615839998571091930, 2416655155),
  (`RhoFloor.Track117.switching_bound, 5493997535186730587, 10494501695844271027, 211692892),
  (`RhoFloor.Track117.switch_tail, 15989974435783637218, 2547528391154974955, 1905762395),
  (`RhoFloor.Track117.live_moment, 13356145776832856293, 3985151108696098893, 2845288243),
  (`RhoFloor.Track117.probe_budget, 15728043971064649906, 17719954163326366139, 1474754627),
  (`RhoFloor.Track117.hit_union, 8742311973508266281, 14058875258439598951, 1166452994),
  (`RhoFloor.Track117.free_coins, 2631212834446536955, 2840253005035250359, 3811997762),
  (`RhoFloor.Track117.adaptive_depth, 16563551425669254582, 12522387984633522464, 485939971),
  (`RhoFloor.Track117.union_tail, 12557891924345566446, 11578558609164183916, 4034140919),
  (`RhoFloor.Track117.simultaneous_switch, 12300088335276787977, 14396518576031646012, 3409768046),
  (`RhoFloor.Track117.direct_product_tail, 76167649470386771, 3977005060665728002, 2508209351),
  (`RhoFloor.Track117.conditioning_restart, 12643001170596250929, 4351348347903454963, 1154489809),
  (`RhoFloor.Track117.polynomial_fits, 15086590433442803102, 5379650048924427344, 413529626),
  (`RhoFloor.Track117.adaptive_separation, 16401118530995369357, 6638127303754927611, 172164211),
  (`RhoFloor.Track117.theta0, 2239788792297520441, 15064448607924153853, 4196667512),
  (`RhoFloor.Track117.theta1, 4185417075855505892, 7100095540867250199, 2426830353),
  (`RhoFloor.Track117.theta2, 1748613386498873026, 9395742701232066884, 1965770552),
  (`RhoFloor.Track117.theta3, 1339143070598512604, 14525194408430278596, 1275045658),
  (`RhoFloor.Track117.theta4, 13676639005572259763, 12041468601732673768, 3075782255),
  (`RhoFloor.Track117.theta5, 12820432624621671887, 3408689816770278336, 1405449337),
  (`RhoFloor.Track117.theta6, 10008969170519370623, 14788051222401837150, 1493294104),
  (`RhoFloor.Track117.theta7, 1567157263163674176, 15637482226965523139, 4190978124),
  (`RhoFloor.Track117.theta8, 12229144075027068881, 5659596496687443952, 2312472620),
  (`RhoFloor.Track117.theta9, 15167170582551799522, 16652793132873025475, 3351718774),
  (`RhoFloor.Track117.theta10, 4086287767499609310, 17883480727260429724, 3885466289),
  (`RhoFloor.Track117.theta11, 13657852864702521967, 10658078516428414220, 2107996693),
  (`RhoFloor.Track117.theta12, 11868719416148193102, 7541562316227178182, 2703998383),
  (`RhoFloor.Track117.theta13, 599330164832388375, 16007950553768354064, 1770873093),
  (`RhoFloor.Track117.theta14, 5629119708174895070, 17942546070515166072, 1973869887),
  (`RhoFloor.Track117.theta15, 3617814759461912718, 2499321077964362503, 663026017),
  (`RhoFloor.Track117.theta16, 16641578344144514829, 5196154619682636642, 3025792299),
  (`RhoFloor.Track117.theta17, 16042264062981410944, 913297263174229665, 3436339455),
  (`RhoFloor.Track117.theta18, 12801131571154066417, 10174210366911783997, 2237843922),
  (`RhoFloor.Track117.theta19, 8568261680852421760, 12633329065826247173, 3546836891),
  (`RhoFloor.Track117.theta20, 486935736853191952, 5420577191886071901, 3603604824),
  (`RhoFloor.Track117.theta21, 12261500896706604410, 6604358567917290964, 352081989),
  (`RhoFloor.Track117.theta22, 947219417760434304, 3805514103250581192, 2396125330),
  (`RhoFloor.Track117.theta23, 16126573344267097091, 5264906818013372520, 3630731038),
  (`RhoFloor.Track117.theta24, 13189028170380965509, 14041435196087290918, 1577786573),
  (`RhoFloor.Track117.theta25, 16382633245559763907, 11821893387546246224, 1190771646),
  (`RhoFloor.Track117.theta26, 17938837173446606242, 13194264230822477380, 4212819977),
  (`RhoFloor.Track117.theta27, 5541060576201189906, 10825340087977972192, 3462450957),
  (`RhoFloor.Track117.theta28, 18282781782150055241, 13757837996018081134, 2178521090),
  (`RhoFloor.Track117.theta29, 9285342014600259622, 5235895688269000440, 208886041),
  (`RhoFloor.Track117.all_theta, 8591126131737836780, 14775528823245482241, 1574855573),
  (`RhoFloor.Track117.two_tables, 13365865331182976149, 1864943324027274020, 917609647),
  (`RhoFloor.Track117.normalize_half, 15241322382108308399, 9864950614607381663, 1898852668),
  (`RhoFloor.Track117.two_usable, 18134788095507068076, 8866057643927012028, 905943055),
  (`RhoFloor.Track117.change_endpoints, 17108202337835917918, 11659710048036436093, 2965529661),
  (`RhoFloor.Track117.bridge_exclusion, 415006911176685277, 2473667547592270311, 1686052548),
  (`RhoFloor.Track117.no_two_two_one, 12715518514047915668, 5006809518062509532, 2949499014),
  (`RhoFloor.Track117.no_product, 1981008307691282644, 10917489970182427288, 1077004047),
  (`RhoFloor.Track117.no_split, 11114405378794425513, 2106147812221177460, 2849863256),
  (`RhoFloor.Track117.no_long_chain, 16585340543613982917, 555286702438465332, 2227324034),
  (`RhoFloor.Track117.no_three_arms, 17138458372490644143, 8967895235943685137, 3184193188),
  (`RhoFloor.Track117.reduced_floor, 15947002727061306548, 7921690803031974142, 3378634036),
  (`RhoFloor.Track117.signed_floor, 1316729158666822114, 14587022764348257094, 3720634532),
  (`RhoFloor.Track117.reduced_minima, 11560060989768472551, 4934339133850533197, 454797458),
  (`RhoFloor.Track117.exact_binary_prices, 10794026962843784405, 14787733568894441933, 3975752221),
  (`RhoFloor.Track117.larger_bonds, 1300212290785240840, 2706242683797167913, 1915413428)]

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
  unless hash ci.type == 1465687711 && hash body == 897562757 do throwError "Master changed"
  let doc ← IO.FS.readFile "sketches/frontier_tracks/track117_seam25b_5over2_ratio_n2logn_4bit_coincidence_and_sigma2_oracle/TRACK117_BRIEF.md"
  let [_, tail] := doc.splitOn "## Ordered signatures\n\n```text\n" | throwError "Missing signatures"
  let [block, _] := tail.splitOn "\n```" | throwError "Signature terminator"
  let lines := (block.splitOn "\n").toArray
  unless lines.size == pins.size && source.size == pins.size && pins.size == 202 do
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
    if (`RhoFloor.Track117).isPrefixOf (privateToUserName n) && !names.contains n then
      throwError "Outside inventory {n}"
  for (n,ci) in env.checked.get.constants.map₂.toList do
    match ci with
    | .defnInfo _ | .thmInfo _ | .inductInfo _ | .ctorInfo _ | .recInfo _ | .quotInfo _ => pure ()
    | _ => throwError "Unexpected local declaration {n}"
  unless mods.size == 39 && numPrivate == 206 && roots.size == 589 && names.size == 589 && names.contains cap do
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
  unless hash (String.Pos.Raw.extract source 0 pos) == 8980325199422641225 do
    throwError "Audit preamble changed"
