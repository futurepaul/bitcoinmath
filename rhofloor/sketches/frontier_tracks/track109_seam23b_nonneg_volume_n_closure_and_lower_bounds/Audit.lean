import Lean
import RhoFloor.Frontier.Track109

open Lean Meta Elab Command

run_cmd do
  if (← getFileMap).source.contains ("#ex" ++ "it") then
    throwError "Premature audit termination"

-- Audit traversal and dual signature checks adapted from Tracks 97, 101, 102 and 105.
-- Ordered direct components. Pins include the rendered length, ordinary text,
-- fully explicit text and the complete constructor representation of the type.
private def typePins : Array (Lean.Name × Nat × UInt64 × UInt64 × UInt64) := #[
  (`RhoFloor.Track109.choose_gap, 185, 1477540761768761893, 4110136884655723355, 9229539277717988204),
  (`RhoFloor.Track109.gap_bits, 157, 2735941195484391842, 13137071119067773053, 17440685922776319406),
  (`RhoFloor.Track109.smart_promise, 179, 8593445094223459900, 1237406422154969640, 12837486384622164512),
  (`RhoFloor.Track109.few_to_gap, 173, 974199179945813009, 18359069973473155476, 10012421046432259881),
  (`RhoFloor.Track109.rational_row, 103, 5564275177450534182, 7252154886335234615, 13737601080729324468),
  (`RhoFloor.Track109.high_bits, 227, 18007778836554523606, 17116657271512231069, 15885540157649765368),
  (`RhoFloor.Track109.lift_accuracy, 134, 2161261383197985310, 16656092848309741351, 12026574224344307446),
  (`RhoFloor.Track109.hashing_window, 321, 16719962855836684051, 13700732449571669216, 10864170213905356955),
  (`RhoFloor.Track109.isolation_sampler, 155, 14038334273003034620, 1700917932738998751, 16827195606576219875),
  (`RhoFloor.Track109.cycle_check, 133, 275565921112918939, 2959482159478207032, 9438879174320045285),
  (`RhoFloor.Track109.forbidden_cycle, 253, 1453310068359030657, 8878109298366604037, 10687736644566315682),
  (`RhoFloor.Track109.cluster_payment, 214, 3942032428734127618, 840373882185390194, 9665342297075617399),
  (`RhoFloor.Track109.every_cut, 155, 10682178169869059601, 7447842422513018404, 3920661983050984810),
  (`RhoFloor.Track109.separate_tests, 336, 16854997514518606780, 592573340583316793, 12375417993751664882),
  (`RhoFloor.Track109.trace_realization, 463, 15970866530984406539, 6754412128758608771, 1217317020515525292),
  (`RhoFloor.Track109.fourier_price, 1190, 12041956325078633002, 1120623036813618145, 9092677686863053228),
  (`RhoFloor.Track109.translation_example, 230, 16878221030776343955, 1089105344135860925, 7323517952130979977),
  (`RhoFloor.Track109.mean_add, 180, 13154249354191891130, 7640818420049641390, 6312542670079638103),
  (`RhoFloor.Track109.mean_scale, 157, 1157644119969053530, 5165568648227840965, 2955510305148357611),
  (`RhoFloor.Track109.mean_step, 181, 1988569235684803428, 12975302499237839676, 8085166030011766921),
  (`RhoFloor.Track109.mean_le, 160, 7226332655931921611, 16540934670306957084, 3450829753275909527),
  (`RhoFloor.Track109.two_readers, 256, 8186604338716936145, 2361500259667351386, 8945530581800354498),
  (`RhoFloor.Track109.read_twice, 294, 16511705142805522864, 4955005826186223168, 4301071911258641913),
  (`RhoFloor.Track109.split_fidelity, 411, 9078547228177884451, 641475496305727252, 1452554666680496553),
  (`RhoFloor.Track109.advice_diagonal, 1074, 1182383077523346495, 583340544796465406, 16353305536768205639),
  (`RhoFloor.Track109.uniform_hiding, 239, 8422705762798555484, 1990485652457534605, 3614255786186172087),
  (`RhoFloor.Track109.bucket_bounds, 277, 821845302837724828, 13381490546063385008, 8427161962898369931),
  (`RhoFloor.Track109.rectangle_sum, 449, 14580140827472089041, 7203687104407120210, 11903859858991373354),
  (`RhoFloor.Track109.two_witness_bound, 554, 2290761407432503769, 4257265725762541022, 136243899770237415),
  (`RhoFloor.Track109.normalized_boundary, 363, 17752138171208155118, 18370400271241174630, 2619895771758587906),
  (`RhoFloor.Track109.gadget_scale, 240, 17233975912275670942, 12940370556897102488, 10773988316935569749),
  (`RhoFloor.Track109.competing_provers, 248, 16453394054655968971, 12960802038126593069, 5753536273179265243),
  (`RhoFloor.Track109.game_flip, 163, 439056982872761978, 10252323175303787460, 17136968991854952192),
  (`RhoFloor.Track109.game_quantifiers, 187, 4614457875020312810, 14968459752318541316, 10448302123573756191),
  (`RhoFloor.Track109.finite_competition, 683, 3145338166013470606, 5178357545064834655, 2642478855944694819),
  (`RhoFloor.Track109.oracle_classes, 917, 8566800369344731815, 7496993432160440698, 17444987311125120171),
  (`RhoFloor.Track109.one_sided_sat, 295, 10449113602694256823, 5199910315017208759, 2535581886077507894),
  (`RhoFloor.Track109.uniform_hierarchy, 608, 14649099635298691847, 7071714319259701186, 1290646712873238610),
  (`RhoFloor.Track109.transcript_product, 208, 13690570725453627113, 15540566684120088874, 6520537268523245795),
  (`RhoFloor.Track109.trigger_partition, 511, 7999478146347901380, 8540495904832268501, 10337606175348949903),
  (`RhoFloor.Track109.simultaneous_triggers, 486, 18342499298432640852, 12629783899351646081, 13508896311384398722),
  (`RhoFloor.Track109.grouped_product, 806, 9289859520829263928, 13561261249460551216, 11432079398261496229),
  (`RhoFloor.Track109.atom_bill, 121, 9702442218255568146, 7462818919423385239, 16671691599645376179),
  (`RhoFloor.Track109.entropy_nonneg, 141, 11624630663465713328, 2708532978865322931, 886906575882534274),
  (`RhoFloor.Track109.entropy_max, 176, 13647217766690258237, 4945359665383340221, 12536798385484420346),
  (`RhoFloor.Track109.info_bound, 308, 17546865198140343912, 14892984774960145057, 4908428659804874762),
  (`RhoFloor.Track109.info_processing, 550, 7798036470510232412, 8204370721649883894, 4333920100201991188),
  (`RhoFloor.Track109.cut_information, 795, 1730311007881866724, 1446778457738388593, 4926608299287352985),
  (`RhoFloor.Track109.wire_entropy, 331, 3116582644298020713, 7481849663635817067, 16685120298260469538),
  (`RhoFloor.Track109.small_sets_entropy, 244, 9213018226353239559, 15023914568627135244, 12630198855934501374),
  (`RhoFloor.Track109.cut_independence, 366, 9946625425968131204, 9248590644935523475, 8644471688156146303),
  (`RhoFloor.Track109.joint_components, 481, 299694037964433879, 5561833992645702187, 16419480422828753817),
  (`RhoFloor.Track109.three_bit_counterexample, 549, 1223564673980206802, 10691543886282622036, 12618576370562901312),
  (`RhoFloor.Track109.relative_entropy, 200, 6031785437224184099, 10200857775990067235, 3197517526496263781),
  (`RhoFloor.Track109.log_sum, 258, 15475326585881835564, 17757163298008330493, 14160381815131972674),
  (`RhoFloor.Track109.kl_processing, 419, 17770363596064599352, 11336658750681470213, 7154979115980013428),
  (`RhoFloor.Track109.infinite_wire, 137, 18238012466831012658, 5275466639384450750, 476692516232986800),
  (`RhoFloor.Track109.enough_rows, 175, 4006951867292988349, 10257434647997122552, 15990005067533302130),
  (`RhoFloor.Track109.layout_model, 568, 18300204257862843268, 17843732785254231287, 7318983255190997879),
  (`RhoFloor.Track109.batch_layout, 644, 6745761066755323432, 15763214512014663467, 9929523768594090285),
  (`RhoFloor.Track109.signed_layout, 107, 10593014942706529506, 14637350158306761407, 12636474761534829340),
  (`RhoFloor.Track109.positive_layout, 108, 14718006143993732352, 16109563250156290042, 11728924985154493823),
  (`RhoFloor.Track109.attained, 256, 11893028368317968539, 6045464587896656810, 11974688558099735304),
  (`RhoFloor.Track109.exact_minima, 178, 6230040952203409040, 3788655228651209427, 17636525528957450),
  (`RhoFloor.Track109.tilted_coin, 153, 14026577260745153494, 4326572455435788105, 1737746561993584743),
  (`RhoFloor.Track109.product_mgf, 259, 9715572449044642887, 2778729740409036864, 13956443816048015378),
  (`RhoFloor.Track109.moment_match, 305, 13050039864415913614, 1305000361990555658, 4047696198609704575),
  (`RhoFloor.Track109.even_moment, 393, 527009393552236971, 3313968363758739662, 16717952880028246795),
  (`RhoFloor.Track109.thinning_tail, 794, 8669585902680466589, 15010819465525007587, 21294580322677233),
  (`RhoFloor.Track109.empty_failure, 112, 17313409749386808198, 3952864071148478323, 1596478576307844842),
  (`RhoFloor.Track109.bank_failure, 99, 4631872859806897411, 8398932206857327936, 7811992107379856203),
  (`RhoFloor.Track109.or_failure, 143, 17319243278444322760, 14637108860572644009, 13325976506340049197),
  (`RhoFloor.Track109.disjoint_retention, 107, 7615520452598601269, 7306637423637788453, 1350750264445124039),
  (`RhoFloor.Track109.abort_weight, 200, 1696242918388260757, 16297267055606035063, 4456061292445270617),
  (`RhoFloor.Track109.product_tail, 271, 3465191552967794703, 4539449984246576726, 6308871899042087276),
  (`RhoFloor.Track109.restricted_rows, 301, 12679264872561240029, 6419914269318396971, 10892957478293183692),
  (`RhoFloor.Track109.global_success, 155, 5449239239043713367, 647487856064152062, 10869282353023834605),
  (`RhoFloor.Track109.eliminate_advice, 308, 12298316167619002246, 5596358273112142410, 10554341344653424946),
  (`RhoFloor.Track109.advice_exponent, 135, 15250825016547260037, 1381771101475850245, 9371649028081373100),
  (`RhoFloor.Track109.single_oracle, 316, 6161121628871478890, 454750043674141157, 12593293108252179375),
  (`RhoFloor.Track109.sampler_barrier, 422, 1196673733882138702, 16832718064425928937, 1697298510177012525),
  (`RhoFloor.Track109.two_sided_row, 126, 2494870598628336285, 18043295581159706646, 13745765521979209277),
  (`RhoFloor.Track109.sampler_example, 167, 11566067538047646925, 9223780100292758287, 6174906794047263711),
  (`RhoFloor.Track109.exponential_precision, 404, 17959056493182382888, 2053469250449166336, 11588780412757802203),
  (`RhoFloor.Track109.product_loss, 173, 3823840234938403561, 14695014933873828673, 18272637188254014188),
  (`RhoFloor.Track109.log_cell, 124, 15481380818236367591, 10571323542669939614, 4969485696075796364),
  (`RhoFloor.Track109.precision_budget, 248, 7466720029740978375, 6952308683972958000, 12089914054689371562),
  (`RhoFloor.Track109.tight_rows, 253, 12636328457933021241, 14383630386763456519, 2632154313255366659),
  (`RhoFloor.Track109.bit_schedule, 125, 17976268336003844468, 11959081265235260968, 11294722053362164125),
  (`RhoFloor.Track109.single_entries, 192, 549076931805936451, 4262193802570532863, 3616171236775457127),
  (`RhoFloor.Track109.pair_entries, 241, 12804750868209791129, 4663015406233997999, 17464426180605622778),
  (`RhoFloor.Track109.single_det, 118, 13553828798012358422, 15316172228061626792, 2524957891066113726),
  (`RhoFloor.Track109.first_det, 101, 539929737019664556, 3570861583711579725, 4637429688044678007),
  (`RhoFloor.Track109.small_det, 130, 9801695913583832283, 15309008852543476344, 3354027796619269911),
  (`RhoFloor.Track109.pair_ranks, 217, 2206283336238343170, 13931491659870625498, 15986297761042708416),
  (`RhoFloor.Track109.mixed_ranks, 659, 9465279458708775826, 2496842321535962134, 14159079780098350684),
  (`RhoFloor.Track109.cut_rank, 172, 2921397383824827914, 12398526404949361335, 11289775837965064159),
  (`RhoFloor.Track109.bridge_exclusion, 129, 3175587694602795519, 11602013658872500504, 5973260193283402319),
  (`RhoFloor.Track109.mixed_exclusion, 129, 9980811857207074300, 1345624258850325701, 12881244678333588815),
  (`RhoFloor.Track109.disjoint_mono, 321, 1796617506421768441, 1242642850390048585, 10483855920208576067),
  (`RhoFloor.Track109.disjoint_add, 247, 12874487480079131751, 2078611664945588386, 7783079325977611409),
  (`RhoFloor.Track109.unique_rectangle, 305, 4721829981658422296, 529501392441230433, 12288947848939720940),
  (`RhoFloor.Track109.disjoint_total, 109, 15085598289375720999, 16791981356467119335, 4360693881661407481),
  (`RhoFloor.Track109.unique_completion, 502, 8679186436823942371, 17640758359436121977, 9023386114768473630),
  (`RhoFloor.Track109.query_depth, 97, 2612067679753476659, 3501518778698822244, 8217612957207063351),
  (`RhoFloor.Track109.two_banks_depth, 108, 10028127069719164773, 14192886735240363144, 15469359227774088799),
  (`RhoFloor.Track109.pair_filler, 160, 10007530999653073299, 13785830242900513532, 17536093266104143493),
  (`RhoFloor.Track109.polynomial_window, 112, 9848839680534804383, 9428075944905878778, 5511397684566977072),
  (`RhoFloor.Track109.deletion_ratio, 153, 17063811012792576738, 10964429953674629326, 4554972125920706040),
  (`RhoFloor.Track109.deletion_vanishes, 308, 2288683976715228658, 4922766092095500076, 2940351110236537608),
  (`RhoFloor.Track109.poison_bill, 292, 5073675187431712107, 7161657295651531557, 6404676245713820244),
  (`RhoFloor.Track109.multirow_scale, 159, 433672249607596544, 5410383671455997263, 18261560711140383971),
  (`RhoFloor.Track109.interpolate_tickets, 205, 1247247554594546098, 4925635616945596764, 5244585808642469514),
  (`RhoFloor.Track109.uniform_translate, 325, 12091554549345601455, 48935959482551560, 15934589441941797918),
  (`RhoFloor.Track109.uniform_coins, 408, 16186263770658169363, 4378682560975245108, 17471907339476662123),
  (`RhoFloor.Track109.polynomial_selection, 459, 10931666343612459110, 6044204689822780660, 14162465479994422214),
  (`RhoFloor.Track109.binary_coefficients, 121, 15330789322956279311, 11512030430359657311, 5310092009538564398),
  (`RhoFloor.Track109.designated_polynomial, 1324, 7412119999816474568, 9209168964503860494, 3107514308258351656),
  (`RhoFloor.Track109.overlap, 192, 12571754663320730099, 6481434735423738311, 17359856004626138152),
  (`RhoFloor.Track109.robust_separator, 718, 2631353958817238070, 17942886281069579702, 5705406135892926924),
  (`RhoFloor.Track109.split_constant, 213, 5521608605974751973, 16957436198790784613, 13340734614594094891),
  (`RhoFloor.Track109.mass_cap, 207, 289667705914720064, 8429275899467038829, 7198607248130955847),
  (`RhoFloor.Track109.exact_separator, 262, 12284717335873387284, 5886906988784005332, 7438872938061818532),
  (`RhoFloor.Track109.signed_cancellation, 284, 1477386955906105261, 2329688166221366073, 1461889899755611655),
  (`RhoFloor.Track109.sparse_boundary, 126, 470824840759013536, 11373685361504000253, 7870381534737876840),
  (`RhoFloor.Track109.forest_charge, 150, 8512064573965695163, 11237868885892885934, 17160004559114639530),
  (`RhoFloor.Track109.forest_robust, 235, 7702440815298506044, 11278767965614094431, 14294666793325478137),
  (`RhoFloor.Track109.forest_floor, 148, 11057694584484875021, 9338978062660262645, 6862574580414300130),
  (`RhoFloor.Track109.signed_witness, 294, 770102017530375428, 16742645721011612417, 6418583002545268707),
  (`RhoFloor.Track109.positive_witness, 292, 126410233671359574, 278987295142397620, 1897262179375949820),
  (`RhoFloor.Track109.tensor_witness, 684, 1296332991074634552, 1458981422674260793, 9626528246583260794),
  (`RhoFloor.Track109.support_of_cycle, 136, 3625643171348324983, 2692466478712315117, 10020399777313347809),
  (`RhoFloor.Track109.cycle_rotation, 152, 4736312209449354709, 18136322136222783794, 4661192940776669423),
  (`RhoFloor.Track109.cycle_reversal, 152, 14410605018763945962, 13686397041010125337, 12282277179413872936),
  (`RhoFloor.Track109.all_orders, 98, 5712175394039912468, 17693794567879426609, 14605726541865596079),
  (`RhoFloor.Track109.one_seed, 389, 12562593704529415208, 13874292999897588552, 7054625329232217723),
  (`RhoFloor.Track109.linear_ambiguity, 1375, 17670813211151850057, 17356163439952546223, 3041651831187050374),
  (`RhoFloor.Track109.polynomial_seed, 147, 13114764662987656416, 7751730991236514151, 3411221988558979202),
  (`RhoFloor.Track109.single_selection_example, 209, 960634042447349836, 16395906424410026220, 13963790493198975872),
  (`RhoFloor.Track109.cut_product, 389, 7525549591229348271, 794234565657214684, 12735443134803027685),
  (`RhoFloor.Track109.positive_completion, 522, 7023333914632172557, 13228963579924509586, 17673225883990286752),
  (`RhoFloor.Track109.query_payment, 363, 10242642802601159258, 5740742295789204257, 18287026337184956374),
  (`RhoFloor.Track109.singleton_depth, 586, 17451126228714532078, 5760280908747458710, 13343115037351753995),
  (`RhoFloor.Track109.positive_edge, 280, 3498260222305220297, 5997300178334536989, 14807770744638719503),
  (`RhoFloor.Track109.tree_conversion, 166, 9076653052993289473, 7535300440483396648, 14007808733983518953),
  (`RhoFloor.Track109.average_step, 255, 9897961395927762367, 4874532521064251117, 1486664349942227939),
  (`RhoFloor.Track109.harris, 329, 13525726940687571975, 17548139213160175468, 4264638236670933068),
  (`RhoFloor.Track109.first_trigger_cell, 407, 1398808922166510085, 14593474421478771758, 8978223349100195012),
  (`RhoFloor.Track109.negative_union, 197, 2585217596481484834, 8989724144646362727, 13425996663421908386),
  (`RhoFloor.Track109.deletion_coupling, 155, 14110652298639930809, 7551881352214213832, 16079796629167805448),
  (`RhoFloor.Track109.coupling_little_o, 273, 1970794328234338826, 12320634532227987782, 8816267787233752225),
  (`RhoFloor.Track109.group_removal, 154, 968692904166241831, 12473973076966767846, 1773798679739538925),
  (`RhoFloor.Track109.group_survival, 148, 10852461919271409662, 2043350714636689911, 4448255148556123269),
  (`RhoFloor.Track109.vanishing_groups, 124, 4732099410783289558, 16245137725956306759, 12936766800303126623),
  (`RhoFloor.Track109.matching_order, 434, 7891036277882189143, 7140099142514866323, 5371299110568619902),
  (`RhoFloor.Track109.scaled_witness, 185, 16360721683666051588, 625851453628192391, 13871197282681560273),
  (`RhoFloor.Track109.coarsen, 254, 12676323014199095386, 6090220274205576355, 15618517850943137134),
  (`RhoFloor.Track109.pin_fourth, 67, 15745236661614358953, 6797729423331032080, 16813930726372360316),
  (`RhoFloor.Track109.leg_limit, 271, 17808500407740317212, 12955300532842844324, 9145881935917934009),
  (`RhoFloor.Track109.chain_count, 377, 8645440245064007837, 8072601475471869361, 11753249852722001280),
  (`RhoFloor.Track109.reduce_diagram, 243, 11945642287883064605, 4323233317479616920, 8001625080451980026),
  (`RhoFloor.Track109.volume_bounds, 190, 10642589535825760919, 3276478781748511135, 155433962983404015),
  (`RhoFloor.Track109.positive_volume, 247, 8971599682167116037, 12177135713922622, 5193061981143554891),
  (`RhoFloor.Track109.residue_cases, 196, 5684211281868006966, 15867249407520800936, 238174182176417162),
  (`RhoFloor.Track109.exact_gap, 920, 192385827685326601, 8384698013370718359, 7280105582535107559),
  (`RhoFloor.Track109.centroid, 375, 15156522711442673706, 15389046586521821864, 17364237280939976621),
  (`RhoFloor.Track109.balance, 181, 1529633820213506829, 12032178834155568923, 9898508584493895501),
  (`RhoFloor.Track109.separator_wires, 173, 5393427991084960828, 17020825117009186941, 4919823509083920314),
  (`RhoFloor.Track109.greedy_matching, 130, 7788730229977322899, 14741680684909075402, 14030668977740263732),
  (`RhoFloor.Track109.exponential_transfer, 116, 6986591673691134439, 7865261428792607493, 12795104972289666554),
  (`RhoFloor.Track109.two_witness_transfer, 113, 12242664400994806769, 15100068550708445751, 10312218986638371452),
  (`RhoFloor.Track109.log_width_barrier, 143, 8008669123676928608, 7829170595148008516, 7926640529550035745),
  (`RhoFloor.Track109.signed_stream, 147, 5631957475805906246, 8264693643151542829, 9838224275878382677),
  (`RhoFloor.Track109.two_unique, 132, 13182613007879450111, 7141977326074358236, 6437435963329891536),
  (`RhoFloor.Track109.scan_lookup, 103, 4358702057456904918, 10327775184956815575, 5962129381711562422),
  (`RhoFloor.Track109.streaming_bill, 190, 4413414800787887423, 16694635522078196780, 17070613531736331590),
  (`RhoFloor.Track109.color_rectangles, 270, 2778169385900432848, 8097434295677091657, 17236703706342085858),
  (`RhoFloor.Track109.color_mass, 144, 10290322922774794623, 9004111609044665710, 7755328651717509856),
  (`RhoFloor.Track109.color_rounding, 335, 16019086145018223363, 13498787302472877652, 747274869572207411),
  (`RhoFloor.Track109.density_slice, 106, 6934051755015670223, 2720435974148192036, 8395476763320259473),
  (`RhoFloor.Track109.aggregate_error, 154, 1788837440254115432, 7503705656468065947, 5060037458432985409),
  (`RhoFloor.Track109.retain_term, 520, 11112454186985310103, 17607915874185369857, 2036436302159384269),
  (`RhoFloor.Track109.junta_contradiction, 352, 13691186312957377350, 7025400096628827298, 12810203528748469128),
  (`RhoFloor.Track109.normalization_gap, 171, 2208655719073355304, 16757756856868315603, 4208832048713898714),
  (`RhoFloor.Track109.completion_rank, 306, 5133726749760752478, 11359117300350066208, 14757329369147261872)]

-- The fresh runtime environment lacks printer extensions. Both passes check the
-- pairing above. During elaboration also reproduce the exact text with notation.
private def signatures (render : Bool) : Lean.MetaM Unit := Lean.withOptions
    (fun opts => ((opts.set `pp.maxSteps 500000).set `pp.deepTerms true).set `pp.explicit false) do
  let brief ← IO.FS.readFile "sketches/frontier_tracks/track109_seam23b_nonneg_volume_n_closure_and_lower_bounds/BRIEF.md"
  let [_, stdout] := brief.splitOn "### Verbatim stdout\n\n```text\n"
    | throwError "Missing signature block"
  let [recorded, _] := stdout.splitOn "\n```"
    | throwError "Missing end of signature record"
  let info ← Lean.getConstInfo `RhoFloor.Track109.track109_master_capstone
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
  unless count == 185 && count == typePins.size && remaining.isEmpty do throwError "Incomplete signature comparison"
  IO.println s!"PASS {count} kernel signatures match BRIEF.md and explicit type hashes"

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

private def cap := `RhoFloor.Track109.track109_master_capstone
private def umbrella := `RhoFloor.Frontier.Track109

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
  (`RhoFloor.Frontier.Track109, #[1,0,1,1,0,1,0]),
  (`RhoFloor.Frontier.Track109Counting, #[11,6,17,9,1,10,6]),
  (`RhoFloor.Frontier.Track109Cycle, #[21,31,52,2,10,8,31]),
  (`RhoFloor.Frontier.Track109Exterior, #[8,1,9,6,0,7,1]),
  (`RhoFloor.Frontier.Track109Finner, #[12,3,15,7,1,9,3]),
  (`RhoFloor.Frontier.Track109Fusion, #[2,0,2,2,0,2,0]),
  (`RhoFloor.Frontier.Track109Gadget, #[8,3,11,5,0,7,3]),
  (`RhoFloor.Frontier.Track109Games, #[24,0,24,8,0,12,0]),
  (`RhoFloor.Frontier.Track109Grouping, #[5,14,19,3,1,4,14]),
  (`RhoFloor.Frontier.Track109Information, #[11,4,15,8,0,10,4]),
  (`RhoFloor.Frontier.Track109Laws, #[15,6,21,7,0,8,6]),
  (`RhoFloor.Frontier.Track109Layouts, #[11,20,31,7,0,8,20]),
  (`RhoFloor.Frontier.Track109Moments, #[13,11,24,5,1,8,11]),
  (`RhoFloor.Frontier.Track109Oracle, #[15,3,18,14,0,14,3]),
  (`RhoFloor.Frontier.Track109Precision, #[9,0,9,6,0,8,0]),
  (`RhoFloor.Frontier.Track109Ranks, #[29,54,83,10,1,19,54]),
  (`RhoFloor.Frontier.Track109Rectangles, #[13,8,21,8,2,9,8]),
  (`RhoFloor.Frontier.Track109Scales, #[5,1,6,5,0,5,1]),
  (`RhoFloor.Frontier.Track109Seeds, #[10,5,15,6,0,8,5]),
  (`RhoFloor.Frontier.Track109Separators, #[14,4,18,10,1,11,4]),
  (`RhoFloor.Frontier.Track109Tables, #[25,9,34,7,1,10,9]),
  (`RhoFloor.Frontier.Track109Thinning, #[7,4,11,4,0,6,4]),
  (`RhoFloor.Frontier.Track109Transmission, #[5,3,8,4,0,5,3]),
  (`RhoFloor.Frontier.Track109Trees, #[4,3,7,2,1,2,3]),
  (`RhoFloor.Frontier.Track109Triggers, #[13,7,20,11,1,11,7]),
  (`RhoFloor.Frontier.Track109Volume, #[14,25,39,9,0,9,25]),
  (`RhoFloor.Frontier.Track109Width, #[13,18,31,11,1,11,18]),
  (`RhoFloor.Frontier.Track109Witnesses, #[9,3,12,9,0,9,3])]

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
  unless roots.size == 573 && distinctNames.size == 573 do throwError "Kernel inventory changed"
  unless capSeen && expected.size == 185 do throwError "Unexpected component count"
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
    if entry.fileName.startsWith "Track109" && entry.fileName.endsWith ".lean" then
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
  let auditSeal : UInt64 := 5192738387433651396
  let [left,right] := source.splitOn ("let " ++ "auditSeal : UInt64 := ") | throwError "Seal marker"
  let check := hash (left ++ (right.dropWhile Char.isDigit).toString)
  unless auditSeal == check do throwError "Unexpected audit source {check}"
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
  let locals := env.checked.get.constants.map₂.toList
  for (n, ci) in locals do
    match ci with
    | .defnInfo _ | .thmInfo _ | .inductInfo _ | .ctorInfo _ | .recInfo _ | .quotInfo _ => pure ()
    | _ => throwError "Unsupported audit declaration {n}"
  usedDefinitions env (Std.HashSet.ofList (locals.map Prod.fst)) `main
  let mods ← moduleList
  let _ ← (audit mods).toIO { fileName := "Audit.lean", fileMap := default } { env := env }
