import Lean
import RhoFloor.Frontier.Track96

-- Proof order, rendered length, BRIEF signature hash and explicit kernel type hash.
-- Hash the derived Expr constructor representation (including universes, implicit
-- arguments and instances) because the cached Expr hash has only 32 bits.
private def typePins : Array (Lean.Name × Nat × UInt64 × UInt64) := #[
  (`RhoFloor.Track96.coordinate_injective, 272, 12941643837445550517, 16942829366306727621),
  (`RhoFloor.Track96.effective_matching, 280, 10379077850885935805, 2695617407286561220),
  (`RhoFloor.Track96.all_targets, 1464, 11511457353649209960, 17090367960344936676),
  (`RhoFloor.Track96.balanced_residue, 129, 3779476105793753985, 15941784140449542854),
  (`RhoFloor.Track96.four_local_mc, 460, 12670912198577250410, 12025533719431006470),
  (`RhoFloor.Track96.reverse_degree, 231, 4166936328323546558, 15626235239716494683),
  (`RhoFloor.Track96.heavy_descent, 273, 737894555905453453, 6648596800250843141),
  (`RhoFloor.Track96.weighted_centroid, 658, 956080576162456764, 15541742965983564534),
  (`RhoFloor.Track96.table_size, 172, 9405328526802969885, 1962730736402259451),
  (`RhoFloor.Track96.tabulate, 215, 14259879157513681658, 5058125155124822242),
  (`RhoFloor.Track96.four_tables, 130, 10034170370798670777, 3859799093600660738),
  (`RhoFloor.Track96.rotate_row, 155, 3609917656510730248, 363816342965396949),
  (`RhoFloor.Track96.rotate_fixed, 167, 7546488407531484612, 10898084013098427677),
  (`RhoFloor.Track96.chart_succ, 268, 3483429801797931499, 5232292343798788159),
  (`RhoFloor.Track96.chart_perm, 125, 17943854105877568031, 4813149681989212777),
  (`RhoFloor.Track96.no_tail, 142, 16967804538873269285, 32362447912622982),
  (`RhoFloor.Track96.chart_bound, 469, 11647711217134907887, 10008593183514825611),
  (`RhoFloor.Track96.low_rank_chart, 275, 7067911681348010334, 15793657850864451119),
  (`RhoFloor.Track96.threshold, 189, 4594195673816663263, 13328708474303040166),
  (`RhoFloor.Track96.genuine_sos, 205, 5364595727978969083, 4068441417750301830),
  (`RhoFloor.Track96.linear_cut, 304, 7813979555671789190, 17245906343249171872),
  (`RhoFloor.Track96.triangle_sum, 135, 1345755477993103978, 12280926658704909834),
  (`RhoFloor.Track96.fast_margins, 245, 4594866221025728304, 8007806914955504726),
  (`RhoFloor.Track96.slow_margins, 228, 11782003952065345543, 216527003751244207),
  (`RhoFloor.Track96.rank_checks, 280, 11831827766494435078, 3900128048168996893),
  (`RhoFloor.Track96.elimination, 574, 11907639820229114603, 17691804273540515073),
  (`RhoFloor.Track96.effective_count, 330, 2314862535921353928, 11857207677213237634),
  (`RhoFloor.Track96.finite_counts, 339, 9474363628751303989, 9120511608516408614),
  (`RhoFloor.Track96.product_rank, 232, 10465819204354841593, 16083506608198900997),
  (`RhoFloor.Track96.quotient_image, 548, 3938668951364210501, 16258158311156103972),
  (`RhoFloor.Track96.spike_weight, 310, 14382253092325931558, 1944590717410036852),
  (`RhoFloor.Track96.clean_spikes, 184, 11704820063334175929, 7643924221504136028),
  (`RhoFloor.Track96.error_escape, 638, 6476334956989508223, 11923483649206893891),
  (`RhoFloor.Track96.xor_kernel, 252, 11236698451828487457, 7075004997909200357),
  (`RhoFloor.Track96.xor_vanishing, 1245, 12687538581741611892, 13971868907788630683),
  (`RhoFloor.Track96.product_vanishing, 997, 2510988217105303534, 7980916346808656125),
  (`RhoFloor.Track96.fourier_mass, 342, 9902364438277090139, 4797547690670907580),
  (`RhoFloor.Track96.pin_extreme, 150, 8363230111532420710, 17161015182472062416),
  (`RhoFloor.Track96.tail_extreme, 165, 10438725969930793753, 4146546420201387267),
  (`RhoFloor.Track96.weighted_floor, 156, 16521657512145844001, 5118347875889774106),
  (`RhoFloor.Track96.scalar_floor, 223, 1515859024100355199, 16781507731298596823),
  (`RhoFloor.Track96.old_law, 243, 5874730820907011090, 8463552152194245145),
  (`RhoFloor.Track96.matching_capacity, 450, 6419486658680422210, 1597255973214750038),
  (`RhoFloor.Track96.triple_law, 486, 2146328653805511077, 3156602456699900259),
  (`RhoFloor.Track96.spin_sq, 140, 1089097809274473689, 15276071923163107079),
  (`RhoFloor.Track96.density_pos, 130, 16045496393580084864, 16193654760028520220),
  (`RhoFloor.Track96.total_mass, 127, 14960209051660538051, 14658569888157300565),
  (`RhoFloor.Track96.factor, 352, 9283197494302752346, 11013381529771919324),
  (`RhoFloor.Track96.bit_avg, 192, 5872366644677417379, 12487393556614351522),
  (`RhoFloor.Track96.pin_fair, 156, 6564535652657815271, 1947211075244942450),
  (`RhoFloor.Track96.fair_factor, 425, 2436364350270046862, 4637809021189489505),
  (`RhoFloor.Track96.disjoint_pair, 220, 13204656203173579620, 17416403187653504073),
  (`RhoFloor.Track96.disjoint_triple, 255, 4629692229598086574, 3228267575149536442),
  (`RhoFloor.Track96.pair_flip, 176, 13447274519225540488, 9363451801857138366),
  (`RhoFloor.Track96.pair_self, 150, 15250733794455663946, 16037837288495438861),
  (`RhoFloor.Track96.shared_left, 201, 3012056832463209287, 5237436067433938212),
  (`RhoFloor.Track96.shared_right, 202, 3957514350280453847, 15946292682496898586),
  (`RhoFloor.Track96.apart_far, 191, 12187204545925206118, 11417676778085065733),
  (`RhoFloor.Track96.product_multiple, 396, 12053318004506039212, 14113255510603451981),
  (`RhoFloor.Track96.boolean_multiple, 295, 15550567877933997351, 1127941078561996556),
  (`RhoFloor.Track96.xor_equations, 662, 16677113299037662605, 6822806324841858869),
  (`RhoFloor.Track96.positive_gram, 259, 6741479997790258357, 15057875688012905339),
  (`RhoFloor.Track96.match_labels, 149, 14333271320814669011, 11295375348478589892),
  (`RhoFloor.Track96.code_injective, 144, 18227208556565446774, 14659818471525222273),
  (`RhoFloor.Track96.make_line, 321, 4013456306752210035, 17699788675878327210),
  (`RhoFloor.Track96.independent_line, 383, 25240759117824534, 8131725843340167417),
  (`RhoFloor.Track96.line_capacity, 251, 7377196866730831344, 7789983326615980613),
  (`RhoFloor.Track96.rectangle_hole, 84, 12427687572478103521, 12968310071575541389),
  (`RhoFloor.Track96.project_rectangle, 351, 7772743034824302238, 4768253735357394475),
  (`RhoFloor.Track96.step_eval, 331, 4677167918942918347, 447873278516511065),
  (`RhoFloor.Track96.square_completion, 343, 16567875637139966186, 12660821185717722979),
  (`RhoFloor.Track96.attained, 321, 9545032669234279248, 17352260949774911534),
  (`RhoFloor.Track96.minimum_change, 776, 9072093278751539743, 16668732964614861586),
  (`RhoFloor.Track96.gain, 835, 17473624647186414798, 10703114757787971335),
  (`RhoFloor.Track96.choose_sign, 695, 13047474026060613390, 6631145769393583526),
  (`RhoFloor.Track96.matching, 192, 13932432176278831731, 9536370623662431018),
  (`RhoFloor.Track96.cycle_line, 213, 12728238999496189565, 11337775314746043516),
  (`RhoFloor.Track96.swap_line, 212, 18207877082645337458, 4400900662178309397),
  (`RhoFloor.Track96.unique_third, 284, 3308427870899803924, 1201083196503052605),
  (`RhoFloor.Track96.within_matching, 284, 3780876892554582923, 8603532132781534517),
  (`RhoFloor.Track96.compatible, 348, 2898425746228593252, 11234246725169919325),
  (`RhoFloor.Track96.moment_spec, 418, 14426106212722403347, 18127818421662820262),
  (`RhoFloor.Track96.force_value, 341, 6319867880509080258, 12745380372737445315),
  (`RhoFloor.Track96.xor_multiple, 444, 17790424921922264496, 1564431002164732468),
  (`RhoFloor.Track96.symmetric_moment, 423, 840364461570794107, 8295899011518984420),
  (`RhoFloor.Track96.chart_count, 118, 12943064207184721169, 8805594349879082065),
  (`RhoFloor.Track96.chart_budget, 145, 8191121889455139660, 1501699803702382600),
  (`RhoFloor.Track96.leading_zeros, 204, 12849559320841195843, 17548239204485276526),
  (`RhoFloor.Track96.tail_room, 119, 12755162013251988233, 6636689546186173481),
  (`RhoFloor.Track96.decoder, 654, 17418895397105183506, 51604768864975950),
  (`RhoFloor.Track96.exact_ratio, 116, 13995869744062501455, 8114432129107425685),
  (`RhoFloor.Track96.pad_floor, 74, 14787108754216529282, 2415585233660494169),
  (`RhoFloor.Track96.parity_necessary, 866, 14314974946849239007, 9005000765307638138),
  (`RhoFloor.Track96.parity_path, 279, 16456341813808404517, 14042395545212677548),
  (`RhoFloor.Track96.path_slots, 139, 606094369456009708, 17094007543943086668),
  (`RhoFloor.Track96.missed_block, 153, 6300042332568378498, 1699945186541193274),
  (`RhoFloor.Track96.monomial_tables, 539, 12478113709756723203, 16919149196927143817),
  (`RhoFloor.Track96.local_bound, 373, 1217336635901821035, 16255070177148180788),
  (`RhoFloor.Track96.cost_identity, 372, 18221673796570510263, 9557495183884412922),
  (`RhoFloor.Track96.drop_step, 639, 8670973196130856863, 1081189285675180300),
  (`RhoFloor.Track96.start, 347, 4202161106970776649, 776511526643032664),
  (`RhoFloor.Track96.sweep_law, 863, 17706907732633395807, 9112334131768660861),
  (`RhoFloor.Track96.certificate, 1067, 1796966186354767314, 18220397753967936254),
  (`RhoFloor.Track96.pure_avoid, 506, 3991419917627136243, 8044909673780339421),
  (`RhoFloor.Track96.label_count, 143, 1288138749444777572, 8911651493372070110),
  (`RhoFloor.Track96.independent, 295, 13001009052831613458, 4576531656922572547),
  (`RhoFloor.Track96.pivot_kernel, 257, 17181642822768857096, 16458534953329647399),
  (`RhoFloor.Track96.label_injection, 92, 17999255257178495841, 1713946748157039783),
  (`RhoFloor.Track96.pivot_line, 178, 15140852128647006287, 3511672584616117756),
  (`RhoFloor.Track96.mixed_counts, 199, 6489364088335631220, 1807624845486936821),
  (`RhoFloor.Track96.densities, 221, 2352816027075164231, 16469032031407327181),
  (`RhoFloor.Track96.region_one, 107, 5580422503727787130, 9679356678267602735),
  (`RhoFloor.Track96.region_two, 103, 6801003892590654816, 7676149852830736159),
  (`RhoFloor.Track96.region_three, 127, 17129373765602480486, 15852204328434757668),
  (`RhoFloor.Track96.region_four, 111, 4534650858299897304, 187885280394898880),
  (`RhoFloor.Track96.covered, 227, 1183569851060606746, 18384942810659754657),
  (`RhoFloor.Track96.prices, 525, 8658708993291810391, 18146671989396360052),
  (`RhoFloor.Track96.equal_loss, 327, 15008560865376588340, 17231980738439362638),
  (`RhoFloor.Track96.selected_pivots, 293, 6254767076501827221, 5376250719080947396),
  (`RhoFloor.Track96.rectangle_lift, 430, 4484866559898517587, 6998794899159982295),
  (`RhoFloor.Track96.cyclic_window, 224, 10465641838862722748, 18299698644366609450),
  (`RhoFloor.Track96.vertex_label, 192, 13667388229747390718, 14051444391740626622),
  (`RhoFloor.Track96.pivot_description, 407, 10879419738050388411, 7706608207051859013),
  (`RhoFloor.Track96.pivot_surjective, 233, 10150864759806158851, 17910943654647207962),
  (`RhoFloor.Track96.consecutive_labels, 280, 16577800713344164838, 11788971069071401263),
  (`RhoFloor.Track96.selected_mem, 198, 14736112448313730801, 9245390265093777268),
  (`RhoFloor.Track96.consecutive_row, 579, 17004921627266544008, 2051643358071463810),
  (`RhoFloor.Track96.independent_projection, 200, 16445660651773955880, 14989868489293254871),
  (`RhoFloor.Track96.least_frequent, 187, 13783727038332288731, 1745932847636054316),
  (`RhoFloor.Track96.contracted, 383, 6820555436783646997, 4622373096948431212),
  (`RhoFloor.Track96.restriction_words, 411, 6484280511119416913, 5773214267221245496),
  (`RhoFloor.Track96.small_hole, 189, 16629946656462781971, 10679431222125222745),
  (`RhoFloor.Track96.direct_restriction, 314, 14760193231482247534, 5167201457845104924),
  (`RhoFloor.Track96.logarithmic_cut, 439, 4057957664029435716, 17437490784953500873),
  (`RhoFloor.Track96.subfunction_floor, 445, 7598394645920256466, 10171337046360857550),
  (`RhoFloor.Track96.block_floor, 630, 6021372826406957223, 114145236446000471),
  (`RhoFloor.Track96.addressed, 304, 2266750540682663525, 2973007401183866996),
  (`RhoFloor.Track96.update_eval, 311, 16650645903159108943, 16295882406076147055),
  (`RhoFloor.Track96.update_pos, 362, 8378539113326472171, 8401685831800226041),
  (`RhoFloor.Track96.scalar_elim, 377, 14914629075660018339, 12493132154613255221),
  (`RhoFloor.Track96.update_inverse, 772, 1968992693206676984, 18083582632286083422),
  (`RhoFloor.Track96.positive_det, 429, 158630772275582236, 2346744163092844254),
  (`RhoFloor.Track96.inverse_block, 434, 11441857357286921550, 6622486616723597010),
  (`RhoFloor.Track96.spin_norm, 153, 5494679253487917585, 2165343200974321282),
  (`RhoFloor.Track96.signed_hit, 259, 7385747891636348585, 997222964423610930),
  (`RhoFloor.Track96.signed_avoid, 307, 16704840140758404698, 15713430250746780210),
  (`RhoFloor.Track96.mixed_avoid, 407, 11518497603899319363, 5029211189712627256),
  (`RhoFloor.Track96.gram_squares, 248, 2813790842200436522, 4972398665473587565),
  (`RhoFloor.Track96.real_squares, 343, 2436585657189440681, 16543158444434042192),
  (`RhoFloor.Track96.real_minimum, 221, 16670461819075123720, 5662595259464001909),
  (`RhoFloor.Track96.four_sos, 1227, 16370273583140691221, 18255370275686661136),
  (`RhoFloor.Track96.affine_dependency, 405, 7917227457783038727, 7128166371148388183),
  (`RhoFloor.Track96.signed_fiber, 383, 16668539459630110926, 18229008323720014931),
  (`RhoFloor.Track96.signed_parity, 716, 7602197861917265202, 3507770333871982654),
  (`RhoFloor.Track96.signed_marginal, 1182, 17246208243443905933, 6818969710246178530),
  (`RhoFloor.Track96.affine_fibers, 283, 10858257464456041550, 404589798232061376),
  (`RhoFloor.Track96.signed_gram, 588, 5479369040993054942, 6486024617917601489),
  (`RhoFloor.Track96.inverse_matrix, 661, 3795092711680875455, 15243999458341271630),
  (`RhoFloor.Track96.cut_count, 236, 8221942867245814905, 17765046170479185970),
  (`RhoFloor.Track96.mask_injective, 106, 7441729445176768969, 14014687599480547317),
  (`RhoFloor.Track96.effective_edges, 256, 17386913842925080795, 11134622818135582557),
  (`RhoFloor.Track96.tree_lift, 275, 5825531795441235227, 1822845117091752879),
  (`RhoFloor.Track96.quotient_cell, 282, 10323442117640902632, 11109155326193956678),
  (`RhoFloor.Track96.branches, 200, 14448128558573246543, 15971024535380011146),
  (`RhoFloor.Track96.internal_count, 189, 16484810333621512836, 6626777245579145866),
  (`RhoFloor.Track96.tree_rank, 433, 16602405582730519781, 8722698129754444783),
  (`RhoFloor.Track96.triangular_rank, 214, 11720826641600946180, 17277929659380477302),
  (`RhoFloor.Track96.triangular_quotient, 554, 4997382493384424217, 423044144429855730),
  (`RhoFloor.Track96.omitted_triples, 225, 9309495085337785502, 10598206550491716317),
  (`RhoFloor.Track96.centroid_hole, 252, 12746407855043390566, 17077346042129906324)]

-- The fresh runtime environment lacks printer extensions. Both passes check the
-- pairing above. During elaboration also reproduce the exact text with notation.
private def signatures (render : Bool) : Lean.MetaM Unit := Lean.withOptions
    (fun opts => (opts.set `pp.maxSteps 500000).set `pp.deepTerms true) do
  let brief ← IO.FS.readFile "sketches/frontier_tracks/track96_seam17c_avoid_below_4m_and_formula_cuts/BRIEF.md"
  let [_, stdout] := brief.splitOn "### Verbatim stdout\n\n```text\n"
    | throwError "Missing signature block"
  let [recorded, _] := stdout.splitOn "\n```"
    | throwError "Missing end of signature record"
  let info ← Lean.getConstInfo `RhoFloor.Track96.track96_master_capstone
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
      let some (name, len, textHash, typeHash) := typePins[count]?
        | throwError "Unrecorded component {n}"
      unless n == name && hash (reprStr ci.type) == typeHash do
        throwError "Explicit kernel type mismatch at {n}"
      let text := (remaining.take len).toString
      unless text.length == len && hash text == textHash do
        throwError "BRIEF.md signature mismatch at {n}"
      if render then
        let e := Lean.mkConst n (ci.levelParams.map Lean.mkLevelParam)
        let fmt := f!"{← Lean.Meta.ppExpr e} : {← Lean.Meta.ppExpr ci.type}"
        let signature := fmt.pretty 120 ++ "\n"
        unless remaining.startsWith signature && text == signature do
          throwError "Printed signature mismatch at {n}"
      remaining := (remaining.drop len).toString
      count := count + 1
  unless count == 170 && count == typePins.size && remaining.isEmpty do throwError "Incomplete signature comparison"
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

private def cap := `RhoFloor.Track96.track96_master_capstone
private def umbrella := `RhoFloor.Frontier.Track96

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
      unless ← Meta.isDefEq ty wanted do throwError "Type mismatch {n}"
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
  (`RhoFloor.Frontier.Track96, #[1,0,1,1,0,1,0]),
  (`RhoFloor.Frontier.Track96Adversary, #[7,2,9,3,1,5,2]),
  (`RhoFloor.Frontier.Track96Blocks, #[7,8,15,3,0,6,8]),
  (`RhoFloor.Frontier.Track96Centroid, #[11,9,20,5,2,6,9]),
  (`RhoFloor.Frontier.Track96Chart, #[31,4,35,7,0,21,4]),
  (`RhoFloor.Frontier.Track96Constants, #[11,5,16,6,0,9,5]),
  (`RhoFloor.Frontier.Track96Elimination, #[10,2,12,6,0,8,2]),
  (`RhoFloor.Frontier.Track96Error, #[6,21,27,3,2,5,21]),
  (`RhoFloor.Frontier.Track96Fibers, #[9,1,10,4,0,7,1]),
  (`RhoFloor.Frontier.Track96Floor, #[6,0,6,4,0,5,0]),
  (`RhoFloor.Frontier.Track96Fourier, #[4,18,22,3,6,3,18]),
  (`RhoFloor.Frontier.Track96Law, #[41,3,44,13,2,25,3]),
  (`RhoFloor.Frontier.Track96Local, #[9,2,11,5,1,7,2]),
  (`RhoFloor.Frontier.Track96Matching, #[16,4,20,7,0,13,4]),
  (`RhoFloor.Frontier.Track96Minimum, #[19,2,21,6,2,12,2]),
  (`RhoFloor.Frontier.Track96Moments, #[21,3,24,10,2,14,3]),
  (`RhoFloor.Frontier.Track96Packing, #[14,19,33,5,0,9,19]),
  (`RhoFloor.Frontier.Track96Pads, #[10,7,17,7,1,8,7]),
  (`RhoFloor.Frontier.Track96Pass, #[30,4,34,7,3,17,4]),
  (`RhoFloor.Frontier.Track96Pivots, #[17,13,30,7,0,12,13]),
  (`RhoFloor.Frontier.Track96Prices, #[27,1,28,7,1,16,1]),
  (`RhoFloor.Frontier.Track96Rectangle, #[23,9,32,10,1,17,9]),
  (`RhoFloor.Frontier.Track96Restriction, #[14,15,29,9,2,11,15]),
  (`RhoFloor.Frontier.Track96Schur, #[10,2,12,6,2,8,2]),
  (`RhoFloor.Frontier.Track96Signed, #[19,4,23,4,1,12,4]),
  (`RhoFloor.Frontier.Track96Squares, #[8,2,10,4,1,7,2]),
  (`RhoFloor.Frontier.Track96Transport, #[12,2,14,7,0,10,2]),
  (`RhoFloor.Frontier.Track96Tree, #[10,4,14,5,0,7,4]),
  (`RhoFloor.Frontier.Track96TreeRank, #[9,4,13,3,1,7,4]),
  (`RhoFloor.Frontier.Track96Triangular, #[4,14,18,2,2,2,14]),
  (`RhoFloor.Frontier.Track96Triples, #[2,6,8,2,1,2,6])]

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
  unless roots.size == 608 && distinctNames.size == 608 do throwError "Kernel inventory changed"
  unless capSeen && expected.size == 170 do throwError "Unexpected component count"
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

def main : IO Unit := do
  Lean.initSearchPath (← Lean.findSysroot)
  let mut mods := #[]
  for entry in ← System.FilePath.readDir "RhoFloor/Frontier" do
    if entry.fileName.startsWith "Track96" && entry.fileName.endsWith ".lean" then
      mods := mods.push (Name.str `RhoFloor.Frontier (entry.fileName.dropEnd 5).toString)
  mods := mods.qsort fun a b => a.toString < b.toString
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
  match Parser.runParserCategory env `term suffix with
  | .error msg => throwError "Expected a single final body {msg}"
  | .ok _ => pure ()
  let input := Parser.mkInputContext source (← getFileName)
  let (_, state, errors) := Parser.parseCommand input { env := ← getEnv, options := ← getOptions } { pos } {}
  unless !errors.hasErrors && input.atEnd state.pos do
    throwError "Audit must be the final command"
  liftTermElabM do signatures true
  let locals := env.checked.get.constants.map₂.toList.map Prod.fst
  usedDefinitions env (Std.HashSet.ofList locals) `main
