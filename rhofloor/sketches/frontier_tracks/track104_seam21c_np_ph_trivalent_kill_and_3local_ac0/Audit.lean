import Lean
import RhoFloor.Frontier.Track104

-- Audit traversal and dual signature checks adapted from Tracks 97, 101 and 102.
-- Ordered direct components. Pins include the rendered length, ordinary text,
-- fully explicit text and the complete constructor representation of the type.
private def typePins : Array (Lean.Name × Nat × UInt64 × UInt64 × UInt64) := #[
  (`RhoFloor.Track104.add_three, 478, 824445232313795740, 10350234036433415714, 4044948514127927560),
  (`RhoFloor.Track104.pair_scan, 602, 9814052874153890674, 14324506925772163046, 7845386333535283759),
  (`RhoFloor.Track104.threshold_circuit, 472, 11516478061400048492, 2791418425249068778, 11899477592274692137),
  (`RhoFloor.Track104.hole_circuit, 583, 5921738591110849913, 12522012358516123697, 188650053510950265),
  (`RhoFloor.Track104.parity_error, 176, 12362759849232955125, 2664737474742333112, 7139749896708535868),
  (`RhoFloor.Track104.true_input, 203, 16689070715423020574, 7516949725694407462, 3928047939484699242),
  (`RhoFloor.Track104.parity_degree, 323, 7168552624826345412, 3253338175692196215, 173571726936703543),
  (`RhoFloor.Track104.first_error, 523, 12876252581252690782, 9968836860894937501, 12025304669046220568),
  (`RhoFloor.Track104.fix_coins, 227, 11015864274013159564, 6730995917150490546, 4696406881618273235),
  (`RhoFloor.Track104.corruption, 616, 5457702228993857617, 5370915399751531627, 1246653150050386075),
  (`RhoFloor.Track104.row_charge, 241, 5724669464809235417, 10995126192814861500, 6020729058029391710),
  (`RhoFloor.Track104.errors_paid, 217, 6345884827340398811, 11153407876050528098, 9602456480137220426),
  (`RhoFloor.Track104.scalar_degree, 211, 7371727387501751401, 7106716746126864857, 2399529087888993562),
  (`RhoFloor.Track104.mask_lower, 181, 16797156997900877104, 4769200031747231406, 15676279231685889408),
  (`RhoFloor.Track104.support_rank_exact, 242, 8482985664693915983, 7508907753988390704, 11999925033222928007),
  (`RhoFloor.Track104.count_factor, 231, 3477858073734343051, 604010567377847766, 4760904871385354542),
  (`RhoFloor.Track104.rectangle_bound, 174, 8489821892905051229, 6822245382257810678, 7325140506446890382),
  (`RhoFloor.Track104.semiring_split, 163, 10862833047268976850, 1977178034689761167, 12549780609153625986),
  (`RhoFloor.Track104.entropy_ceiling, 125, 6360385223581244817, 17301547703084234285, 14713307259564426495),
  (`RhoFloor.Track104.missing_variable, 202, 16109512289553022235, 11199573342711409602, 13660413828776865914),
  (`RhoFloor.Track104.or_degree, 252, 15300197113737323015, 121335632661922168, 15200368231935456641),
  (`RhoFloor.Track104.coefficient_count, 133, 9052684008691435445, 4770314814575870056, 8760946927767642864),
  (`RhoFloor.Track104.central_upper, 88, 13739468170022855659, 6275467635494565729, 15665827813873265077),
  (`RhoFloor.Track104.odd_layers, 86, 14403951920048952528, 8936722984341251601, 11270488645341751671),
  (`RhoFloor.Track104.strip, 90, 13460899524316913583, 15754541580102581518, 2786998204988058572),
  (`RhoFloor.Track104.majority_tail, 210, 9006301422581748200, 16778265967777667968, 589971403945891444),
  (`RhoFloor.Track104.low_rate, 151, 9306115060597942297, 14558135022672054881, 5270958723422818098),
  (`RhoFloor.Track104.basis_complete, 209, 837923354644641487, 10344490333386212100, 11151398561589540475),
  (`RhoFloor.Track104.cube_root_regime, 399, 3058811038970758716, 13088532722550538741, 9344233321923240444),
  (`RhoFloor.Track104.degree_restrict, 292, 10418911582168301221, 9488174610097417907, 703834522156348496),
  (`RhoFloor.Track104.deterministic_hole, 823, 17829643766283858432, 10426329705204712690, 9225854340638260540),
  (`RhoFloor.Track104.tower_hole, 751, 1387216311012886316, 9007317691868800442, 7525176178999472756),
  (`RhoFloor.Track104.hole_example, 275, 1994381111020718298, 13516053373993632173, 13844505082192451500),
  (`RhoFloor.Track104.input_wire, 328, 9892037192591506021, 12121608831333573871, 17550593747546049256),
  (`RhoFloor.Track104.xor_wire, 515, 10932520383863821078, 7455034478163923305, 9598087036170403757),
  (`RhoFloor.Track104.raise_wire, 438, 9057219785367571925, 12422301521601723026, 6439899788946187257),
  (`RhoFloor.Track104.nor_wire, 527, 8139438760182301044, 8690840775523561924, 11284152600356475735),
  (`RhoFloor.Track104.ac_cover, 1795, 248912774142698867, 7961435526547160681, 5404357348849964740),
  (`RhoFloor.Track104.depth_schedule, 171, 9718071639159852265, 5772838213550418457, 8811799234082769080),
  (`RhoFloor.Track104.budget_example, 249, 12461013501725301073, 9271451207018862641, 6353209882255446494),
  (`RhoFloor.Track104.scan_exact, 145, 2010721545312516844, 9507712613249131991, 14029555612752376325),
  (`RhoFloor.Track104.scan_value, 189, 3784422468919267091, 1692812433371367201, 15185613098273213325),
  (`RhoFloor.Track104.wire_linear, 310, 16415577078190791309, 5989754010746604967, 13283571946301792139),
  (`RhoFloor.Track104.product_surjective, 166, 17851821385515078059, 3772209433296038619, 16998951026218817819),
  (`RhoFloor.Track104.post_value, 320, 12443074624678170228, 14212150140929097548, 1999318679709873547),
  (`RhoFloor.Track104.translation_linear, 401, 6690896293096705158, 7846494995886771021, 17578032650357654994),
  (`RhoFloor.Track104.compiled_cover, 1064, 5426305782752005516, 3153332227794917590, 9896489970369001721),
  (`RhoFloor.Track104.zero_checks_hole, 538, 10354085769870302935, 10258601495933264550, 2175701041444740904),
  (`RhoFloor.Track104.check_degree, 320, 16378684268792274639, 9703192743277196570, 9236452641167250749),
  (`RhoFloor.Track104.parity_fair, 138, 10804147169422937042, 8841219073467360254, 8236904644938011728),
  (`RhoFloor.Track104.mask_count, 180, 13787185449901179922, 12441520169839030814, 2341372340479809826),
  (`RhoFloor.Track104.rr_fill, 576, 9717766559360430894, 7464725070809693012, 9597655501701494863),
  (`RhoFloor.Track104.tower_ledger, 185, 36050342261510374, 10658294860192373584, 15076406506139598598),
  (`RhoFloor.Track104.repair_budget, 641, 12271388361702298258, 15069128532111654342, 15561028189433010671),
  (`RhoFloor.Track104.marginal, 498, 10668137126952429485, 15832958088824978529, 2576308312586440495),
  (`RhoFloor.Track104.thin_mask, 474, 2351532262537758549, 10741013611257462892, 8236825884067734953),
  (`RhoFloor.Track104.shifted_payload, 618, 1144285878052212776, 7223854539282454370, 11385431785267979979),
  (`RhoFloor.Track104.all_syndromes, 719, 5135203982812240260, 13358236495037956598, 6787612723650816043),
  (`RhoFloor.Track104.hole, 308, 15715248010508699686, 16715940803208149723, 13441515312450143006),
  (`RhoFloor.Track104.decode, 300, 16899315165431532363, 6599796918001421994, 5722688782787250634),
  (`RhoFloor.Track104.shared_product, 229, 17674821486069338984, 18070635063916486332, 5550071083720684675),
  (`RhoFloor.Track104.three_local, 130, 16526612360745772068, 13854817354095758688, 7036155843527376071),
  (`RhoFloor.Track104.affine_chain, 287, 5340166114059855432, 15863815869103914199, 15622079867477090859),
  (`RhoFloor.Track104.degree_base, 159, 4445654232649287524, 4828182574479339205, 3945349563301068079),
  (`RhoFloor.Track104.degree_step, 221, 6655543065554663221, 18400154244639482763, 13449194731822706764),
  (`RhoFloor.Track104.degree_sum, 222, 5271852827048635698, 313519831274587856, 44790419873680966),
  (`RhoFloor.Track104.degree_shift, 202, 3017909014165750706, 5605726098517406635, 15121498530892971447),
  (`RhoFloor.Track104.degree_scale, 217, 6898477278455048209, 2387864050362091561, 10333148582395166528),
  (`RhoFloor.Track104.degree_product, 234, 7790805463030846926, 17155510503914616580, 10668801441973156626),
  (`RhoFloor.Track104.degree_const, 148, 1896541205113718385, 4845970616936428626, 7444794538501889287),
  (`RhoFloor.Track104.system_degree, 255, 2287246254145103591, 48116746951542068, 15786991418481457023),
  (`RhoFloor.Track104.raise_degree, 184, 6800637049970951772, 10432465684056348406, 12714638251728585880),
  (`RhoFloor.Track104.sparse_add, 169, 14381672978170486539, 14106812845050651082, 10902303845321213027),
  (`RhoFloor.Track104.ball_test, 377, 9075623348216363274, 11522175953558565284, 8221701244586121502),
  (`RhoFloor.Track104.decoded_forms, 496, 13583785812192092200, 8513845000241538601, 7896352406408087229),
  (`RhoFloor.Track104.decoded_triples, 348, 13074506268650424788, 16403502564634632749, 2159626628303461971),
  (`RhoFloor.Track104.linear_onto, 336, 13418724413410584174, 8170885125647938108, 6639924742934648935),
  (`RhoFloor.Track104.chain, 249, 1932570013168415155, 14972833015719820282, 18219570740159689127),
  (`RhoFloor.Track104.reverse_link, 221, 6349633414520277843, 5717660851444084082, 6512025939750590862),
  (`RhoFloor.Track104.separated_vertices, 182, 16978680411439185074, 17725473145997625868, 17344705923336381525),
  (`RhoFloor.Track104.agreement, 596, 7619891773357461806, 17163134916158250659, 2895831319780300285),
  (`RhoFloor.Track104.private_leaf, 506, 8034494543118267699, 4158824478021856434, 13522157874385019641),
  (`RhoFloor.Track104.forest_forcing, 579, 17588497200932013004, 2240800311823913278, 13897048050756618770),
  (`RhoFloor.Track104.local_dichotomy, 261, 6052725293277127250, 17655077021976843997, 17907677615230224623),
  (`RhoFloor.Track104.no_local_cover, 650, 2786132588183889120, 11239663721380710263, 13227932323344477142),
  (`RhoFloor.Track104.coordinate_triples, 372, 9857155576616008173, 11342010174046127911, 2834439603456423607),
  (`RhoFloor.Track104.linear_triple, 239, 5190429102636474455, 5720952271046154338, 13300148276512145426),
  (`RhoFloor.Track104.ring_support, 207, 12191696467360682391, 4154889422818927322, 6511215611006017590),
  (`RhoFloor.Track104.large_counts, 120, 1090649535100610718, 15042452720002395493, 2959195982931918933),
  (`RhoFloor.Track104.existential_net, 428, 18347551756770322337, 18080863252463133187, 18052888771041163925),
  (`RhoFloor.Track104.negate_net, 286, 2909300586461820328, 6883519312489671782, 2671887378123322408),
  (`RhoFloor.Track104.cost_polynomial, 159, 3067654843745438630, 11310097071467524331, 2396575641132772638),
  (`RhoFloor.Track104.hierarchy, 330, 2576004225217756706, 6173390576890798020, 3680895866752607376),
  (`RhoFloor.Track104.universal_semantics, 160, 697363278739585459, 14224185609471486008, 17959267976575448343),
  (`RhoFloor.Track104.alternating_example, 216, 15343003755253700044, 11800082005275796134, 14499105512385382207),
  (`RhoFloor.Track104.half_cube, 112, 3498521581783626214, 15491512438244759734, 14638195651080227785),
  (`RhoFloor.Track104.majority_gap, 354, 1597910153285143871, 8111387564793009106, 7721507612046394962),
  (`RhoFloor.Track104.slices, 437, 7325419204599070957, 1770840368506242271, 11944809290599416141),
  (`RhoFloor.Track104.two_column_hole, 759, 16404118781628293288, 17792677959952474525, 219081876277357539),
  (`RhoFloor.Track104.gap_witness, 209, 13153701669976138049, 2324500622185425112, 12706484158075876583),
  (`RhoFloor.Track104.bits_card, 89, 7231146987912228700, 12568216786287330901, 8664986934747139538),
  (`RhoFloor.Track104.uniform_fiber, 290, 5361777322531853968, 7318399846317911067, 1414723906415088034),
  (`RhoFloor.Track104.affine_pair, 179, 2240087781895509677, 2297196356584294961, 2826204831377276342),
  (`RhoFloor.Track104.singleton_bound, 291, 4256357851810604107, 10453547942593806992, 8702710748209730517),
  (`RhoFloor.Track104.eighth, 221, 10648128480690615425, 16156194107001274742, 8333756218870976793),
  (`RhoFloor.Track104.miss_bound, 88, 2819605497006309223, 5514897743592210624, 14977358915741937615),
  (`RhoFloor.Track104.common_list, 256, 5635950911888629101, 16632039650363294249, 11940757448371511810),
  (`RhoFloor.Track104.simultaneous, 242, 10390180449639957384, 17278484696652134354, 15258849929450830949),
  (`RhoFloor.Track104.cube_parity, 275, 12578682704506249604, 10481971176311534253, 5052619070124475265),
  (`RhoFloor.Track104.orthogonal_size, 242, 9674538614713594166, 279365492213491796, 13058486967577928867),
  (`RhoFloor.Track104.eval_degree, 205, 11271992961028857103, 4230107111754410336, 8523262105903636314),
  (`RhoFloor.Track104.support_rank, 290, 5278391689626307470, 6677823150664751011, 1711260754545501710),
  (`RhoFloor.Track104.majority_bound, 336, 6426923860686481507, 15527787317265241890, 1854725433976347695),
  (`RhoFloor.Track104.joint_distance, 362, 9247926453417298506, 15637947462502461607, 14241039716148122355),
  (`RhoFloor.Track104.full_adder, 139, 13542323370307555246, 9245218727883693764, 11844043893245445500),
  (`RhoFloor.Track104.carry_bill, 241, 5136651798950312069, 6796995025004494878, 9778348219347697495),
  (`RhoFloor.Track104.fiber_model, 511, 7114878628508240149, 4200207453853972083, 15875197705945411966),
  (`RhoFloor.Track104.rr_model, 267, 16735961900174012206, 10418989307374709311, 1389522981084301634),
  (`RhoFloor.Track104.shifted_control_example, 155, 3133916210486701247, 10051242032323059296, 8213275415523223496),
  (`RhoFloor.Track104.positive_stretch_model, 254, 1885590593283834402, 4184941269130719063, 13756252706392962044),
  (`RhoFloor.Track104.half_ball, 114, 16241679706720825841, 15454829025408019696, 6620018572124095745),
  (`RhoFloor.Track104.triangular, 158, 9565721184069478210, 1685447882196966877, 12896831884004399275),
  (`RhoFloor.Track104.annihilator, 466, 461136954548897298, 15083480303045104449, 10481929694968431473),
  (`RhoFloor.Track104.projection, 248, 5058055181345267920, 8008466060305402311, 1510058825069267654),
  (`RhoFloor.Track104.mc_lower, 712, 9351861144508520790, 45786136067694966, 980104625911127145),
  (`RhoFloor.Track104.independent_forms, 474, 573566289908976442, 15498205753743017761, 16156204405867822987),
  (`RhoFloor.Track104.optimal_locality, 916, 8131484717400346853, 12551970044491982935, 12816875549030857432),
  (`RhoFloor.Track104.optimal_degree, 485, 9869958686764322399, 8773943688415310192, 16464531642785851518),
  (`RhoFloor.Track104.sparse_examples, 293, 11781439857414557873, 866299549418352662, 16268481251394032614),
  (`RhoFloor.Track104.circuit_restrict, 290, 7302948565938741068, 13001191731403206894, 14640473447879629354),
  (`RhoFloor.Track104.restrict_padded, 328, 12284772922227645130, 236741549512609851, 15812659890184969033),
  (`RhoFloor.Track104.screening_transfer, 1747, 15715682965539670641, 15055327688839378395, 6234754321749862586),
  (`RhoFloor.Track104.screened_gate, 531, 836885656267071068, 6018849809646042458, 14251377374511706039),
  (`RhoFloor.Track104.collision, 222, 2266586907782223649, 12090979451686596058, 10904584461335355229),
  (`RhoFloor.Track104.halve, 158, 8792858714029383501, 9888688866740981693, 13409934848997381210),
  (`RhoFloor.Track104.singleton_part, 281, 3148074834365452976, 3006701254215028291, 8504911362248699376),
  (`RhoFloor.Track104.check_address, 146, 6369024223266019908, 14824699012574372726, 15117882712903746416),
  (`RhoFloor.Track104.split_readout, 225, 8693698301598747350, 3325447547481284205, 5805553650305786598),
  (`RhoFloor.Track104.split_cost, 151, 3734053751654190632, 3666539000256581897, 11334689219775277423),
  (`RhoFloor.Track104.sparse_bill, 440, 2053186198980508737, 16862703493421314011, 7094919295832659888),
  (`RhoFloor.Track104.sparse_scale, 143, 12143903436736626210, 3372376824707641916, 4837081904868239382),
  (`RhoFloor.Track104.sparse_obstruction, 1293, 7724045700773542440, 18078379220471462981, 1025357257798678683),
  (`RhoFloor.Track104.rules_net, 85, 15008405847731727555, 11491917069824545841, 11048627528815553316),
  (`RhoFloor.Track104.rewire, 244, 7943780359688063771, 6050831429209675781, 6409912427265639389),
  (`RhoFloor.Track104.lift_net, 199, 13009117930825914754, 11383388710651085086, 3448110467142600581),
  (`RhoFloor.Track104.multiply_all, 261, 5942632618670596567, 10174197870551942505, 16154576571100167560),
  (`RhoFloor.Track104.controlled_table, 453, 11334364845923547285, 3168639806899741566, 1586405290711770643),
  (`RhoFloor.Track104.control, 258, 18380319641562231010, 11735420578982019648, 15661442677245998241),
  (`RhoFloor.Track104.complement_net, 187, 5135305443928439565, 12801488701631094656, 13111441716513447705),
  (`RhoFloor.Track104.sum_bit, 88, 7423034260865579783, 10708871914049265014, 5070346508144225517),
  (`RhoFloor.Track104.affine_test, 377, 10107901369686714534, 3257321057866707995, 7839583467019301170),
  (`RhoFloor.Track104.hash_test, 297, 12986165578210410741, 8224603953548750393, 879811394657876260),
  (`RhoFloor.Track104.copy_tree, 243, 6871705742161485650, 17415618362194296264, 4856178816104441562),
  (`RhoFloor.Track104.volume, 216, 5916366757029197692, 14278220226536702454, 14296315962432410775),
  (`RhoFloor.Track104.score_contract, 265, 7159437788571381439, 2944248511167608318, 308748687767733899),
  (`RhoFloor.Track104.gap_model, 182, 14955138688009471434, 5356923753146477941, 8752063735342007670),
  (`RhoFloor.Track104.endpoint_mass, 106, 9871252520853385601, 9258742495319592934, 17450740486334881444),
  (`RhoFloor.Track104.distinct_clocks, 182, 5822369944037374086, 15654282309943617335, 12974912800688234245),
  (`RhoFloor.Track104.table_length, 170, 8293987462202715401, 870161920167423216, 18080904679081052235),
  (`RhoFloor.Track104.screened, 192, 18387679443549309597, 18082402625730121858, 7438783802151501335),
  (`RhoFloor.Track104.image_certificate, 170, 7993115015415871849, 3057032531822513442, 13603148831785539186),
  (`RhoFloor.Track104.oracle_clock, 182, 13835485603867815244, 10107540635031484387, 4835867810453377603),
  (`RhoFloor.Track104.pin_padding, 228, 18095146271278130990, 8586280706863237150, 4649024634612909230),
  (`RhoFloor.Track104.power_slack, 121, 384048459674551753, 16535309749953194100, 1543103742140838122),
  (`RhoFloor.Track104.short_list, 1005, 12960980124624185198, 13877635552419351263, 13694441401327532676),
  (`RhoFloor.Track104.finite_screen, 177, 12737627406212263931, 2488657288779050816, 14479939811231200520),
  (`RhoFloor.Track104.gate_step, 420, 11167539368577093442, 17867194548827380057, 8341056813227912191),
  (`RhoFloor.Track104.unroll, 229, 13569057913968804933, 11501104800623072593, 12078229046911471321),
  (`RhoFloor.Track104.np_network, 435, 8628989699026051585, 16343874852547489083, 1170159293428162837),
  (`RhoFloor.Track104.ph_network, 327, 3586348949386679936, 6774655424382695247, 1618741332902552660),
  (`RhoFloor.Track104.ring_reduction, 239, 3553382558613286242, 11798016937901198699, 7614357196978771945),
  (`RhoFloor.Track104.alternating_matrix, 286, 7945048866494878919, 11842583478755657205, 11277527060639760527)]

-- The fresh runtime environment lacks printer extensions. Both passes check the
-- pairing above. During elaboration also reproduce the exact text with notation.
private def signatures (render : Bool) : Lean.MetaM Unit := Lean.withOptions
    (fun opts => ((opts.set `pp.maxSteps 500000).set `pp.deepTerms true).set `pp.explicit false) do
  let brief ← IO.FS.readFile "sketches/frontier_tracks/track104_seam21c_np_ph_trivalent_kill_and_3local_ac0/BRIEF.md"
  let [_, stdout] := brief.splitOn "### Verbatim stdout\n\n```text\n"
    | throwError "Missing signature block"
  let [recorded, _] := stdout.splitOn "\n```"
    | throwError "Missing end of signature record"
  let info ← Lean.getConstInfo `RhoFloor.Track104.track104_master_capstone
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
  unless count == 172 && count == typePins.size && remaining.isEmpty do throwError "Incomplete signature comparison"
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

private def cap := `RhoFloor.Track104.track104_master_capstone
private def umbrella := `RhoFloor.Frontier.Track104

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
  (`RhoFloor.Frontier.Track104, #[1,0,1,1,0,1,0]),
  (`RhoFloor.Frontier.Track104Adder, #[11,13,24,4,0,6,13]),
  (`RhoFloor.Frontier.Track104Approximation, #[12,12,24,8,0,10,12]),
  (`RhoFloor.Frontier.Track104Barriers, #[11,1,12,9,0,10,1]),
  (`RhoFloor.Frontier.Track104Baseline, #[18,12,30,12,0,15,12]),
  (`RhoFloor.Frontier.Track104Circuits, #[11,2,13,7,0,7,2]),
  (`RhoFloor.Frontier.Track104Compiler, #[26,6,32,9,0,18,6]),
  (`RhoFloor.Frontier.Track104Cover, #[30,11,41,14,0,20,11]),
  (`RhoFloor.Frontier.Track104Degree, #[18,9,27,13,0,15,9]),
  (`RhoFloor.Frontier.Track104Forest, #[20,4,24,11,0,13,4]),
  (`RhoFloor.Frontier.Track104Hierarchy, #[16,3,19,8,0,11,3]),
  (`RhoFloor.Frontier.Track104Hole, #[8,8,16,5,0,7,8]),
  (`RhoFloor.Frontier.Track104Isolation, #[18,22,40,8,0,12,22]),
  (`RhoFloor.Frontier.Track104Majority, #[13,8,21,8,0,12,8]),
  (`RhoFloor.Frontier.Track104Models, #[4,3,7,4,0,4,3]),
  (`RhoFloor.Frontier.Track104Obstruction, #[8,7,15,5,0,6,7]),
  (`RhoFloor.Frontier.Track104Optimal, #[4,1,5,4,0,4,1]),
  (`RhoFloor.Frontier.Track104Screen, #[10,0,10,4,0,7,0]),
  (`RhoFloor.Frontier.Track104Sparse, #[10,7,17,9,0,9,7]),
  (`RhoFloor.Frontier.Track104Tensor, #[23,6,29,12,0,15,6]),
  (`RhoFloor.Frontier.Track104Transfer, #[23,9,32,12,0,18,7]),
  (`RhoFloor.Frontier.Track104Unroll, #[8,0,8,6,0,6,0])]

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
  unless roots.size == 447 && distinctNames.size == 447 do throwError "Kernel inventory changed"
  unless capSeen && expected.size == 172 do throwError "Unexpected component count"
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
    if entry.fileName.startsWith "Track104" && entry.fileName.endsWith ".lean" then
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
