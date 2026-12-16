import Lean
import RhoFloor.Frontier.Track108

-- Audit traversal and dual signature checks adapted from Tracks 97, 101, 102 and 105.
-- Ordered direct components. Pins include the rendered length, ordinary text,
-- fully explicit text and the complete constructor representation of the type.
private def typePins : Array (Lean.Name × Nat × UInt64 × UInt64 × UInt64) := #[
  (`RhoFloor.Track108.bidiagonal, 224, 9900955227710301930, 3754922526075902124, 17666760671814897478),
  (`RhoFloor.Track108.bilinear_cancel, 209, 11995502260794798965, 14849690050875643990, 3221339057875298978),
  (`RhoFloor.Track108.matched_mass, 230, 13732483871856611347, 17308433069889973241, 9142557460871724839),
  (`RhoFloor.Track108.support_block, 151, 5643412320201976149, 17217155898910958642, 4222130795080753321),
  (`RhoFloor.Track108.support_masses, 234, 5810767802949549604, 12172011921090989525, 18324004291903916116),
  (`RhoFloor.Track108.retain_error, 108, 4744419223951009292, 3262510743361372528, 17945251059749155820),
  (`RhoFloor.Track108.repeated_abs, 231, 14143856380467321781, 14442787907048828020, 5469228159722708939),
  (`RhoFloor.Track108.law_lift, 196, 3520621050193621315, 14108504528590950939, 494915007905971115),
  (`RhoFloor.Track108.additive_lift, 191, 2696648457629135651, 2786712840290802602, 3864770125792107599),
  (`RhoFloor.Track108.bit_cancel, 72, 13501632525629089186, 13944668586290440838, 10225426689790318392),
  (`RhoFloor.Track108.bit_square, 72, 8158920452739315807, 17436183845951382011, 8191197174626662925),
  (`RhoFloor.Track108.sum_bits, 124, 13563606686084819154, 1245786069001695637, 14149836467736697893),
  (`RhoFloor.Track108.cross_term, 176, 9882650052712712165, 8151515090988321310, 10005636106364460959),
  (`RhoFloor.Track108.rounding, 196, 14553770683442475754, 11133287408021675608, 13579526500797574896),
  (`RhoFloor.Track108.powers, 262, 1828938023000236439, 16445693418648007242, 1486553451057047684),
  (`RhoFloor.Track108.forced_move, 159, 19601253561480102, 11835098793975345708, 11290747515644667406),
  (`RhoFloor.Track108.split_prices, 376, 9974608300699979132, 12766709433535275635, 6828639384484723306),
  (`RhoFloor.Track108.support_choice, 120, 6181930143886781375, 8018144392083101299, 2785693839823707079),
  (`RhoFloor.Track108.interpolate, 131, 17765083317296248199, 7024655812878809907, 17250515093250108477),
  (`RhoFloor.Track108.unary_convex, 116, 8040646740714991416, 121381393640730249, 2540254650640261566),
  (`RhoFloor.Track108.dual_line, 193, 2827968480158855838, 9338540307579694824, 10502180372480563989),
  (`RhoFloor.Track108.dispatch, 124, 1302105550348771025, 11586998997717394446, 704565167226316043),
  (`RhoFloor.Track108.crossing, 140, 7839798413669940396, 2147748991620157576, 6598379053461231455),
  (`RhoFloor.Track108.tight_dispatch, 569, 6845503827068326309, 2820461065138482369, 2479319831210077665),
  (`RhoFloor.Track108.many_pairs, 245, 8583497702450251337, 7183667419145345900, 5397084264137134645),
  (`RhoFloor.Track108.conditional_pairs, 244, 503695095717074547, 9469565029421065542, 2215370123572443581),
  (`RhoFloor.Track108.late_prefix, 282, 16177126585355090760, 11905917044042620401, 15396939797068154826),
  (`RhoFloor.Track108.raw_cost, 161, 17649737057460169655, 335585981152379433, 8423739540374772403),
  (`RhoFloor.Track108.empty_system, 178, 13594402112038482729, 3080091400305454698, 8933991529949900700),
  (`RhoFloor.Track108.cyclic_split, 159, 9480497308541329764, 17457435350535243789, 15428137539100261459),
  (`RhoFloor.Track108.plane_exclusion, 121, 11121282912148536222, 14692654200392806715, 16928307492894224391),
  (`RhoFloor.Track108.forbidden_walsh, 202, 10617813702610384758, 10391037217761684979, 7987182488385354252),
  (`RhoFloor.Track108.cyclic_terminal, 164, 12418748669658189323, 3830704100804399024, 13834964383027365363),
  (`RhoFloor.Track108.cyclic_clock, 236, 18111914318120202710, 788948180389998601, 16162520754896457090),
  (`RhoFloor.Track108.binary_prefix, 144, 1358457644743121242, 3706081397062736609, 5624533877231071740),
  (`RhoFloor.Track108.cyclic_tree, 269, 15235120842617429954, 11872383236178061240, 12169714993926244892),
  (`RhoFloor.Track108.many_clock, 131, 12883767978745750013, 1900246870253011265, 12448018725962645421),
  (`RhoFloor.Track108.conditional_clock, 307, 11579716146010416920, 5502444496549958094, 3860302056965956406),
  (`RhoFloor.Track108.class_charge, 171, 9488438160867870459, 12778400776321383741, 6601328051463054972),
  (`RhoFloor.Track108.low_clock, 143, 11423104379043705889, 10515042469287120118, 11671602585848823747),
  (`RhoFloor.Track108.pair_dispatch, 216, 11171901421075824349, 9157149494349891225, 12122020684337417438),
  (`RhoFloor.Track108.consistent_class, 250, 823157737444257430, 9294760728952371095, 507086661722888158),
  (`RhoFloor.Track108.layer_one, 337, 6920283604230185503, 16564706386352954060, 12506981861663734531),
  (`RhoFloor.Track108.layer_two, 75, 1063653611959298446, 14510735278295728520, 2723484603441710837),
  (`RhoFloor.Track108.layer_three, 93, 11117729338461853112, 14436450493608285479, 3018178878701459610),
  (`RhoFloor.Track108.gamma_next, 112, 18068712317375063004, 11023213825788339270, 10886395404643308185),
  (`RhoFloor.Track108.depth_step, 220, 10168113451041516393, 459611098084389918, 16957024502048077951),
  (`RhoFloor.Track108.root_exists, 63, 7523406717434888120, 1004420462411455487, 14677304936804420538),
  (`RhoFloor.Track108.cancel_outside, 140, 8775030677401611367, 3844048156923845544, 15571802929767525095),
  (`RhoFloor.Track108.character_span, 577, 10087162152986859880, 11491191452634673992, 17575172486143191863),
  (`RhoFloor.Track108.tail_contradiction, 666, 10647487556061309152, 16531242882733735401, 5540981421124365643),
  (`RhoFloor.Track108.interpolate_trit, 446, 1106573679475386227, 3697405085908534948, 2499035410090546202),
  (`RhoFloor.Track108.four_test_recovery, 911, 6234946768059373626, 16492123107639903132, 655691363990632972),
  (`RhoFloor.Track108.easy_cosets, 339, 16369231541208108075, 805250159406458593, 4282321547910176657),
  (`RhoFloor.Track108.direction_count, 214, 9146622236574934131, 14056394333692214562, 4344805459843898663),
  (`RhoFloor.Track108.small_ball, 233, 8067294740727402671, 10833276658963489913, 10704001185414336854),
  (`RhoFloor.Track108.first_ball, 133, 7261534400195611812, 10685072608514166669, 15302239975093548186),
  (`RhoFloor.Track108.second_ball, 128, 1064517465885005806, 7049288493736102894, 8446466876189469389),
  (`RhoFloor.Track108.reverse_clock, 244, 3901209291804676447, 5312673258149091289, 4420284150957798261),
  (`RhoFloor.Track108.triangular_mass, 281, 9502923417103340345, 7468311404782968344, 12273684614469230961),
  (`RhoFloor.Track108.prefix_mass, 306, 5992584235679727240, 4752002640055519903, 13391083297232068593),
  (`RhoFloor.Track108.full_mass, 282, 8164043394506149606, 12747576121456004169, 7604773576127821602),
  (`RhoFloor.Track108.prefix_cauchy, 133, 18251637895479841338, 15632320914410658246, 18230380079256255937),
  (`RhoFloor.Track108.holder_cost, 213, 14814716842652134441, 12389229594577446242, 16100472254582955158),
  (`RhoFloor.Track108.compress_three, 199, 1304375483022516723, 7420148927811071202, 13746737292138679569),
  (`RhoFloor.Track108.final_pair, 212, 17863062530908428364, 3880851133792989546, 6309301606555563957),
  (`RhoFloor.Track108.compress_step, 262, 8760905596648902629, 8267295831351583114, 15283825116390030074),
  (`RhoFloor.Track108.modular_gadget, 292, 9408939064460299243, 157212442776954637, 13218618878594329544),
  (`RhoFloor.Track108.leaf_shape, 240, 4026282198031542135, 11944076595393501192, 4526784240061153646),
  (`RhoFloor.Track108.tree_size, 78, 16341944267563506773, 3631135020387641069, 15764180554868593548),
  (`RhoFloor.Track108.leaf_fiber, 159, 10939908074147527821, 4984731078993808977, 10865042172832348032),
  (`RhoFloor.Track108.label_set, 141, 8701567278056959778, 9204773362016763030, 18197437043196090970),
  (`RhoFloor.Track108.leaf_distribution, 112, 15279725237030835764, 4811650037576299898, 5682481428031396347),
  (`RhoFloor.Track108.independent_moment, 268, 3644361135140282544, 13327565668912572521, 118620958704364449),
  (`RhoFloor.Track108.pair_law, 327, 11478645881670055781, 13376216756650270583, 7343924050294058996),
  (`RhoFloor.Track108.negative_moment, 374, 14583375221968239344, 10697694187331746988, 2129430371662084845),
  (`RhoFloor.Track108.moment_powers, 78, 8297337029171960156, 12710013731788262611, 9935108422980252),
  (`RhoFloor.Track108.rate_78, 50, 3790831256289121195, 8239810608289576756, 15280674582001892063),
  (`RhoFloor.Track108.rate_34, 49, 17985739157711481753, 3118751361731137969, 9882921033315187259),
  (`RhoFloor.Track108.holder_saving, 208, 2050623769541552137, 16165256496834613311, 10433394285404278210),
  (`RhoFloor.Track108.prefix_saving, 186, 14277110852378317289, 6799554101222880677, 10344751972669948644),
  (`RhoFloor.Track108.class_mixture, 201, 12759242142929751618, 1476207343907420900, 14790992859572659228),
  (`RhoFloor.Track108.prefix_charge, 287, 9833804344449561232, 3456292748750030734, 12154605021528011620),
  (`RhoFloor.Track108.greedy_pack, 274, 2239970015291599289, 5116566952252253218, 13774390458829966960),
  (`RhoFloor.Track108.four_cauchy, 137, 244142137682184100, 3605659168991311333, 6838370607161956304),
  (`RhoFloor.Track108.four_offsets, 422, 792676510579643352, 2457084458015169287, 12431063480021614126),
  (`RhoFloor.Track108.fair_step, 171, 3501336360636825273, 17169605156081186785, 17592965423364016526),
  (`RhoFloor.Track108.three_eighths, 116, 5544644367342424610, 8826466285467760796, 12696968923959819063),
  (`RhoFloor.Track108.simultaneous_trits, 104, 4333697101357676466, 14809024483365836051, 12196883032200336399),
  (`RhoFloor.Track108.recover_trit, 129, 4356112980984324113, 12076906438253118800, 15396582226342848094),
  (`RhoFloor.Track108.delta_gate, 118, 6946411433741060737, 14372544005338720892, 17039901250750423980),
  (`RhoFloor.Track108.active_pin, 193, 5453926732095717841, 11858233162341109367, 14497117426326410907),
  (`RhoFloor.Track108.inactive_pin, 116, 10412181211373954638, 16328737645982005277, 4615343831441108690),
  (`RhoFloor.Track108.fresh_span, 234, 5175757682403159911, 17373214113024082525, 4026880140351857082),
  (`RhoFloor.Track108.greedy_next, 217, 698428284875019475, 9090202672367189283, 10147739878503030209),
  (`RhoFloor.Track108.greedy_obstruction, 462, 11998546099019631367, 7517627834304670284, 6295111619697752892),
  (`RhoFloor.Track108.low_suffix, 99, 1068394042363961776, 4633004839835057105, 1670302245498642155),
  (`RhoFloor.Track108.checked_trace, 504, 3062779604551636915, 1956958512528028456, 15180223579336053034),
  (`RhoFloor.Track108.guessed_characters, 455, 42136751723006044, 4369155613081812087, 14651831707096538446),
  (`RhoFloor.Track108.shear, 189, 14026964875710449078, 13279130036503388958, 1114770385308676803),
  (`RhoFloor.Track108.orient_raw, 96, 15165895317300626137, 9341369906741849985, 3190581011832785095),
  (`RhoFloor.Track108.absorb, 203, 9287897678139571495, 12935071100854751605, 15277450631357451092),
  (`RhoFloor.Track108.return_binary, 203, 16395597167258924029, 6032893834177096390, 10914794845511501660),
  (`RhoFloor.Track108.return_unary, 177, 9663070652494119392, 12654190737432766449, 13991782681671945839),
  (`RhoFloor.Track108.restore, 149, 1404785936669762058, 14968811241645979684, 13786775935107721988),
  (`RhoFloor.Track108.even_six, 128, 17630362237355582280, 3534683932085214980, 15876907302227573772),
  (`RhoFloor.Track108.five_unary, 146, 2720419336643507, 15224509981799069162, 12080208912622823692),
  (`RhoFloor.Track108.radical_shift, 388, 4412117628632541908, 4570636259482933776, 10623203046606783569),
  (`RhoFloor.Track108.radical_rank, 340, 5429349268353503384, 5798364052213414885, 9947384110161770169),
  (`RhoFloor.Track108.frequency_test, 585, 13268687073049165984, 4366703376637432453, 10546124500396393627),
  (`RhoFloor.Track108.frequency_dimension, 454, 2836055250389751358, 11416589174525032346, 8403246829537818605),
  (`RhoFloor.Track108.three_rows, 305, 13363441070384470331, 1675459425214993211, 8592270012680149238),
  (`RhoFloor.Track108.reverse_step, 312, 10439159679829787006, 11063676907729852982, 4133541252918287208),
  (`RhoFloor.Track108.transpose_scan, 220, 15333661514086919456, 9534871429957090085, 9897367027363526895),
  (`RhoFloor.Track108.reverse_phase, 533, 8011924633135284868, 4397468145287193152, 7709703248296106395),
  (`RhoFloor.Track108.stopped_depth, 167, 8869445981384146017, 11013796703806568586, 1706942291285521123),
  (`RhoFloor.Track108.stopped_leaves, 187, 16146090137982546957, 12445328274985443298, 17143865671400940941),
  (`RhoFloor.Track108.thresholds, 239, 17008267224085795990, 437207520559660704, 10614652395128260895),
  (`RhoFloor.Track108.entropy_powers, 106, 16398068363324475915, 13948478482041611979, 16443503886258747076),
  (`RhoFloor.Track108.clause_gap, 611, 8100383569232135591, 18132611058681085845, 13770722109324010397),
  (`RhoFloor.Track108.route_shift, 666, 9757780890391893526, 8635934065101190326, 6062150390622229222),
  (`RhoFloor.Track108.travel_cons, 204, 11516384231976395176, 17555773837672416438, 14000319402586336221),
  (`RhoFloor.Track108.route_cost, 174, 10783595468390240047, 7522396356484048826, 9623085102594311801),
  (`RhoFloor.Track108.routed_clause, 318, 3094138171978687209, 8170415241412983609, 147941429363286610),
  (`RhoFloor.Track108.honest_route, 126, 219195919329905428, 10932742545286023496, 16965052933889985672),
  (`RhoFloor.Track108.routed_sound, 339, 6116555017099207589, 15083267681642686456, 8467304624042229554),
  (`RhoFloor.Track108.routed_witness, 158, 4843982762045625963, 16010807236513069218, 12625931329619408727),
  (`RhoFloor.Track108.reverse_solution, 362, 16718128487732310230, 12630949978530380399, 8644669586230703664),
  (`RhoFloor.Track108.reverse_masks, 488, 14636587128185993278, 6765362426850488235, 7554798239147881869),
  (`RhoFloor.Track108.two_copies, 260, 1437645650198720103, 4285089737823733519, 4721717614210216786),
  (`RhoFloor.Track108.shared_failure, 241, 6183194917297909495, 17200367204290363996, 12341596049063481103),
  (`RhoFloor.Track108.perfect_extension, 211, 2385104409568796463, 9449818964455747209, 12126241466315389468),
  (`RhoFloor.Track108.universal_selector, 541, 18036579264707506564, 3824294841308259979, 6048960968249631933),
  (`RhoFloor.Track108.small_leaf_mass, 128, 8428012996442756143, 18200697213252848111, 1792413645156172245),
  (`RhoFloor.Track108.padded_leaves, 161, 160607431012790150, 9632589131055261543, 8890092595621459799),
  (`RhoFloor.Track108.query_obstruction, 346, 13599788153138168426, 6831778774772433213, 8043090477471799843),
  (`RhoFloor.Track108.discount_add, 145, 15783546296746519417, 8153272329530165918, 11386827759136167409),
  (`RhoFloor.Track108.rounded_upper, 126, 12702301564782499074, 10555108042720671026, 2791270669519877115),
  (`RhoFloor.Track108.paid, 125, 10729502055145083193, 14217769442269436920, 1203165947067871798),
  (`RhoFloor.Track108.rank_two_price, 134, 13277642460427438805, 3086816976063609659, 18269559496873820937),
  (`RhoFloor.Track108.rank_three_price, 142, 11582146097327739502, 16935562525961473315, 8313651885274071713),
  (`RhoFloor.Track108.unary_price, 119, 8044122566782303350, 3437626827539580301, 3395139765938161720),
  (`RhoFloor.Track108.fibonacci_price, 115, 14062772876930803371, 8095010069685055560, 3176172222208744284),
  (`RhoFloor.Track108.paid_tree, 285, 8341027064754206540, 15833405846375595867, 17853081859821751918),
  (`RhoFloor.Track108.partition_cons, 401, 7058440921488193527, 7954421172019819769, 615823810413130900),
  (`RhoFloor.Track108.partition_nil, 144, 17323134956376374665, 2198429361770890099, 4080689052823140161),
  (`RhoFloor.Track108.stats_cons, 289, 13119746686293092566, 10119284685033721007, 10220332472322833985),
  (`RhoFloor.Track108.stream_unique, 151, 8988711233594178132, 17989099524987284889, 9985737726240940616),
  (`RhoFloor.Track108.stream_size, 284, 13089555220210939372, 16059754509305940825, 9174778506897065497),
  (`RhoFloor.Track108.mask_partition, 362, 7279836079348857135, 16086995291480286973, 14645361860081966060),
  (`RhoFloor.Track108.pattern_count, 104, 14828961547886975559, 525124407731597514, 17023865805816583221),
  (`RhoFloor.Track108.sparse_stream, 371, 11354600397446552298, 1131761309274661649, 5019662558132676450),
  (`RhoFloor.Track108.cell_exact, 149, 8041069420992283334, 2697429139543439532, 15312581993333806356),
  (`RhoFloor.Track108.pair_sum, 821, 1499544580860435345, 3043290109039893543, 270918777725604330),
  (`RhoFloor.Track108.triangular_substitution, 609, 5319794596664304318, 6192538197437906896, 799870928178032896),
  (`RhoFloor.Track108.one_raw_form, 320, 14296853584734173334, 6042074379699723071, 18349436669694094177),
  (`RhoFloor.Track108.verifier_clock, 191, 9235849769552336837, 6110582613423441113, 11699451872005844891),
  (`RhoFloor.Track108.unary_gap, 171, 7884946567745091380, 15391871764203964642, 18214380697475762501),
  (`RhoFloor.Track108.hierarchy_transfer, 1125, 2703655375066290685, 6485489472280349681, 16357482110607804902),
  (`RhoFloor.Track108.binary_inverse, 207, 14009963585144668055, 9558727103984166505, 12698255074597055023),
  (`RhoFloor.Track108.unary_inverse, 182, 9613754302228289882, 8837798765027457018, 3729640696018523311),
  (`RhoFloor.Track108.second_pass, 558, 15576677598606891907, 13092139567769895943, 14456017977491437457),
  (`RhoFloor.Track108.cyclic_example, 84, 6882396544519382187, 3294983655815445700, 17867303928466063293),
  (`RhoFloor.Track108.translated_example, 155, 1088788581640771835, 4449940214732486470, 14931866127874356661),
  (`RhoFloor.Track108.gate_expansion, 198, 8717326553347015323, 13163591775625255438, 8390634564121682191),
  (`RhoFloor.Track108.affine_expansion, 556, 4326472329862937900, 5221331380671996915, 14499285428860569180),
  (`RhoFloor.Track108.system_walsh, 628, 10916656596426076700, 10680285187917735036, 8669122963804252659),
  (`RhoFloor.Track108.joint_rank, 556, 5713081281698368311, 2817836084075136989, 17660733142124150574),
  (`RhoFloor.Track108.fiber_cancellation, 437, 2609512159401293080, 15686272161503180744, 11286729851049882795)]

-- The fresh runtime environment lacks printer extensions. Both passes check the
-- pairing above. During elaboration also reproduce the exact text with notation.
private def signatures (render : Bool) : Lean.MetaM Unit := Lean.withOptions
    (fun opts => ((opts.set `pp.maxSteps 500000).set `pp.deepTerms true).set `pp.explicit false) do
  let brief ← IO.FS.readFile "sketches/frontier_tracks/track108_seam22a_dual_fourier_past_1p185_and_paired_3n/BRIEF.md"
  let [_, stdout] := brief.splitOn "### Verbatim stdout\n\n```text\n"
    | throwError "Missing signature block"
  let [recorded, _] := stdout.splitOn "\n```"
    | throwError "Missing end of signature record"
  let info ← Lean.getConstInfo `RhoFloor.Track108.track108_master_capstone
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
  unless count == 169 && count == typePins.size && remaining.isEmpty do throwError "Incomplete signature comparison"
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

private def cap := `RhoFloor.Track108.track108_master_capstone
private def umbrella := `RhoFloor.Frontier.Track108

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
    if let some (.opaqueInfo _) := consts.find? n then
      throw (IO.userError s!"Opaque declaration {n}")
    match consts.find? n with | some (.defnInfo _) | some (.opaqueInfo _) => pure () | _ => continue
    unless seen.contains n do throw (IO.userError s!"Unreachable definition {n}")
    count := count + 1
  unless count > 0 do throw (IO.userError s!"No kernel definitions for {root}")
  IO.println s!"PASS {count} kernel definitions reachable from {root}"

private def moduleSizes : Array (Name × Array Nat) := #[
  (`RhoFloor.Frontier.Track108, #[1,0,1,1,0,1,0]),
  (`RhoFloor.Frontier.Track108Additive, #[12,3,15,9,0,11,3]),
  (`RhoFloor.Frontier.Track108Base, #[4,1,5,4,0,4,1]),
  (`RhoFloor.Frontier.Track108Clock, #[21,6,27,11,0,17,6]),
  (`RhoFloor.Frontier.Track108Cost, #[4,0,4,4,0,4,0]),
  (`RhoFloor.Frontier.Track108Cyclic, #[8,1,9,8,0,8,1]),
  (`RhoFloor.Frontier.Track108Depth, #[17,3,20,11,0,16,3]),
  (`RhoFloor.Frontier.Track108Directions, #[16,3,19,8,0,12,3]),
  (`RhoFloor.Frontier.Track108Entropy, #[4,5,9,4,0,4,5]),
  (`RhoFloor.Frontier.Track108Mass, #[8,0,8,5,0,7,0]),
  (`RhoFloor.Frontier.Track108Modular, #[17,11,28,9,0,12,10]),
  (`RhoFloor.Frontier.Track108Moments, #[10,3,13,10,0,10,3]),
  (`RhoFloor.Frontier.Track108Packing, #[8,6,14,7,0,7,6]),
  (`RhoFloor.Frontier.Track108Pair, #[13,5,18,11,0,12,5]),
  (`RhoFloor.Frontier.Track108Return, #[16,20,36,10,0,12,20]),
  (`RhoFloor.Frontier.Track108Reverse, #[14,7,21,8,0,10,7]),
  (`RhoFloor.Frontier.Track108Routing, #[13,3,16,8,0,10,3]),
  (`RhoFloor.Frontier.Track108Scan, #[4,1,5,2,0,3,1]),
  (`RhoFloor.Frontier.Track108Selector, #[8,3,11,7,0,7,3]),
  (`RhoFloor.Frontier.Track108Splits, #[12,4,16,8,0,11,4]),
  (`RhoFloor.Frontier.Track108Streams, #[13,8,21,8,0,11,8]),
  (`RhoFloor.Frontier.Track108Trace, #[6,4,10,4,0,4,4]),
  (`RhoFloor.Frontier.Track108Transfer, #[7,0,7,3,0,4,0]),
  (`RhoFloor.Frontier.Track108Transform, #[5,4,9,5,0,5,4]),
  (`RhoFloor.Frontier.Track108Walsh, #[10,7,17,5,0,7,7])]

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
    roots := roots ++ data.constNames
    hidden := hidden + num
    hiddenThms := hiddenThms + priv
    helpers := helpers + gen
    IO.println s!"{m} {total-num} {num} {total} {pub} {priv} {pub+gen} {hiddenInfo}"
  unless roots.size == 359 && distinctNames.size == 359 do throwError "Kernel inventory changed"
  unless capSeen && expected.size == 169 do throwError "Unexpected component count"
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
    if entry.fileName.startsWith "Track108" && entry.fileName.endsWith ".lean" then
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
