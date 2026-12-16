import Lean
import RhoFloor.Frontier.Track100

-- Proof order, rendered length, BRIEF signature hash and explicit kernel type hash.
-- Hash the derived Expr constructor representation (including universes, implicit
-- arguments and instances) because the cached Expr hash has only 32 bits.
private def typePins : Array (Lean.Name × Nat × UInt64 × UInt64) := #[
  (`RhoFloor.Track100.dag_trace, 272, 9252315547392708547, 10404893003205219022),
  (`RhoFloor.Track100.pin_output, 453, 17452973209783895254, 9881704553013206287),
  (`RhoFloor.Track100.trivalent_bill, 251, 7195192817406193368, 2202998270170859035),
  (`RhoFloor.Track100.maximal_width, 271, 5596539898209490617, 844582105863435550),
  (`RhoFloor.Track100.global_avoid, 573, 8837643418242632797, 11797603227397823187),
  (`RhoFloor.Track100.mux_budget, 242, 8362966308879573943, 4915379100923264492),
  (`RhoFloor.Track100.avoid_witness, 313, 6114203996173014883, 16274134935949744900),
  (`RhoFloor.Track100.joint_syndrome, 676, 16683556003964322355, 10986329177219088550),
  (`RhoFloor.Track100.spike_atom, 260, 13600239103967169362, 11461507226382859170),
  (`RhoFloor.Track100.chart_exponents, 155, 11533546863034671894, 505454823883506079),
  (`RhoFloor.Track100.shattered_rank, 173, 17445631248098134886, 3913524885455992004),
  (`RhoFloor.Track100.sauer_closure, 195, 8192347599889067862, 3682798949300459048),
  (`RhoFloor.Track100.degree_twelve, 310, 16028386387747946126, 16675096761473318568),
  (`RhoFloor.Track100.corrected_miss, 233, 17377385615039942386, 13692792342372750195),
  (`RhoFloor.Track100.chart_examples, 376, 8620775232027355792, 7324859422838634969),
  (`RhoFloor.Track100.interpolate_union, 545, 826674572779266441, 9913593100360915973),
  (`RhoFloor.Track100.interpolate_example, 384, 10160149433042423925, 10135019779028643164),
  (`RhoFloor.Track100.binary_order, 66, 2370102964634197604, 1341278167827177360),
  (`RhoFloor.Track100.tower_irreducible, 185, 1445730537236764644, 4483606362669699148),
  (`RhoFloor.Track100.half_condition, 224, 1501933409288783118, 7274151883462641428),
  (`RhoFloor.Track100.conditional_union, 338, 911823882779339817, 5205419534934984627),
  (`RhoFloor.Track100.rare_keys, 236, 1448851772361157824, 10152942589086659753),
  (`RhoFloor.Track100.original_keys, 204, 152063862106536812, 9856767165991292569),
  (`RhoFloor.Track100.stretch_ceiling, 165, 9245963616801806823, 4702312436288553385),
  (`RhoFloor.Track100.list_optimum, 267, 14101658337076442198, 17955097728953548171),
  (`RhoFloor.Track100.subfamily_ceiling, 381, 9814158705433760567, 2248330484526096776),
  (`RhoFloor.Track100.decoder_witness, 216, 6043383394467878932, 244820958889777230),
  (`RhoFloor.Track100.path_mass, 440, 15294431268825251252, 9987540768866559864),
  (`RhoFloor.Track100.path_example, 171, 12523163575407219898, 10697767812857301249),
  (`RhoFloor.Track100.rich_threshold, 147, 9973734631791024804, 7567405447849597358),
  (`RhoFloor.Track100.many_products, 477, 1249764210376227297, 1351799334090985172),
  (`RhoFloor.Track100.trace_product, 523, 1018491415805483, 7570686175240988979),
  (`RhoFloor.Track100.polynomial_example, 328, 215968137882333722, 9285005666338490671),
  (`RhoFloor.Track100.flat_code, 202, 16219187970401147167, 6849435140990851550),
  (`RhoFloor.Track100.directional_exists, 135, 3843922655675117519, 10792863553174325154),
  (`RhoFloor.Track100.prime_stabilizer, 226, 17045074272080204113, 2541113907041161899),
  (`RhoFloor.Track100.prime_product_span, 393, 10618978827613570307, 4359928212740384147),
  (`RhoFloor.Track100.product_example, 160, 2771188665763028893, 13036574477325412857),
  (`RhoFloor.Track100.finite_parameters, 1289, 12108019766265523424, 11112832310127085851),
  (`RhoFloor.Track100.finite_arithmetic, 207, 10891553118447653079, 15528602171999848123),
  (`RhoFloor.Track100.finite_coefficient, 304, 4379402820364071454, 9162342713860619660),
  (`RhoFloor.Track100.finite_directional, 84, 498106739327186801, 3710502088408081522),
  (`RhoFloor.Track100.finite_clean, 405, 17987397396282963991, 3867454413217308795),
  (`RhoFloor.Track100.loss_bound, 138, 2360584938040526079, 14993669031284140076),
  (`RhoFloor.Track100.fifths, 163, 13741648388281940683, 18220380690956059844),
  (`RhoFloor.Track100.flag_decomposition, 462, 13785856571162215101, 3986390606664715960),
  (`RhoFloor.Track100.rich_count, 194, 2919581462874769831, 1838201487672921529),
  (`RhoFloor.Track100.residue_blocks, 234, 15504554371608807059, 7612686828794318959),
  (`RhoFloor.Track100.dense_blocks, 1089, 16742800671081614270, 12723508417976813701),
  (`RhoFloor.Track100.pinning_counts, 216, 16478396115851196052, 18425466092750344740),
  (`RhoFloor.Track100.free_hole, 216, 7761188705567595951, 4535299666793547568),
  (`RhoFloor.Track100.exact_pins, 295, 12338719032153867485, 6743001621051798151),
  (`RhoFloor.Track100.one_pin_onto, 90, 6728955665068682896, 14821225672760398489),
  (`RhoFloor.Track100.caro_wei, 308, 3906900374147617185, 17045343843306024488),
  (`RhoFloor.Track100.adaptive_slack, 349, 12145710878386537706, 11143394422358542253),
  (`RhoFloor.Track100.exceptional_pair, 142, 11711356941608761362, 6825452529352670222),
  (`RhoFloor.Track100.projection_full, 271, 1589965043590394893, 12234431537945331435),
  (`RhoFloor.Track100.frontier_examples, 300, 17605745929181275900, 17553433017065677442),
  (`RhoFloor.Track100.symmetric_features, 150, 7830650730184526974, 18298841377995744705),
  (`RhoFloor.Track100.gram_trace, 223, 14250527936261466101, 4020834177710768337),
  (`RhoFloor.Track100.tensor_bias, 367, 10092089834592818918, 7095405954831192914),
  (`RhoFloor.Track100.tensor_example, 264, 16367088277452541494, 8136316712148480695),
  (`RhoFloor.Track100.empirical_rate, 158, 9351407353758221234, 5752209194012607437),
  (`RhoFloor.Track100.grid_coefficient, 336, 12262463460356206369, 7535055071961346187),
  (`RhoFloor.Track100.zero_sum_grid, 266, 4978450107438167306, 14729288705533700720),
  (`RhoFloor.Track100.restricted_sums, 262, 4978608578983949718, 14857972559823306113),
  (`RhoFloor.Track100.guards_disjoint, 267, 6723109200445757857, 18039978896198663307),
  (`RhoFloor.Track100.guard_data, 321, 24657424859142335, 14580508850365727454),
  (`RhoFloor.Track100.even_toggle, 622, 2430193924339286406, 4819715460994733507),
  (`RhoFloor.Track100.guarded_involution, 235, 13375417706985951762, 10482912694670606978),
  (`RhoFloor.Track100.uniform_bound, 526, 11057600929807576860, 128063286665078854),
  (`RhoFloor.Track100.clean_witness, 263, 8816123649510550523, 7463666063215952282),
  (`RhoFloor.Track100.powered, 203, 13210732696945337067, 5508533564020007328),
  (`RhoFloor.Track100.diagonal_sum, 377, 13521799925000902501, 2237111023918286629),
  (`RhoFloor.Track100.off_diagonal, 511, 7226843630785899376, 2486871097625987379),
  (`RhoFloor.Track100.full_mixed, 521, 4289146631367110301, 5703264300809137954),
  (`RhoFloor.Track100.scalar_from_mask, 520, 12189932632494652211, 1283355701569023261),
  (`RhoFloor.Track100.kill_last, 477, 18250955782705652389, 18299896514051520001),
  (`RhoFloor.Track100.clean_to_vector, 219, 8502609498492598649, 8101175226262236173),
  (`RhoFloor.Track100.vector_bound, 348, 747901167246764993, 15384833049057709344),
  (`RhoFloor.Track100.clean_bound, 392, 15011805099963438012, 15844507319836811493),
  (`RhoFloor.Track100.moore_nonsingular, 213, 2414216349435976192, 9233968128660642208),
  (`RhoFloor.Track100.moore_image, 334, 6044347552450925558, 1065747632330422763),
  (`RhoFloor.Track100.rich_image, 409, 10586351355114705762, 8508248712478634442),
  (`RhoFloor.Track100.moore_example, 177, 12479440973081224067, 148043028081831968),
  (`RhoFloor.Track100.one_hot, 176, 341413718396316975, 2525762888606005734),
  (`RhoFloor.Track100.parsimonious, 234, 9146357010913564340, 5282605597913108786),
  (`RhoFloor.Track100.padding_fit, 251, 13625388508575504557, 2399173181714321371),
  (`RhoFloor.Track100.padding_slope, 116, 10416871566546760811, 13053139580270125730),
  (`RhoFloor.Track100.label_unique, 93, 3941462808886144085, 4308207763647791889),
  (`RhoFloor.Track100.padding_examples, 261, 7683551788546945133, 11521215218900216524),
  (`RhoFloor.Track100.determinant_space, 392, 4574858049153289779, 12247544904995736705),
  (`RhoFloor.Track100.select_rows, 966, 14444731391862396932, 8327539510299054128),
  (`RhoFloor.Track100.derivative_sum, 831, 9084056211228834633, 7971855377564943926),
  (`RhoFloor.Track100.explicit_directional, 812, 10649561380581657560, 8461952561279471303),
  (`RhoFloor.Track100.exponent_choice, 310, 356906076274321631, 2158821663534311945),
  (`RhoFloor.Track100.vandermonde_nonzero, 367, 5197489530603835675, 1015780308454637922),
  (`RhoFloor.Track100.spare_waste, 129, 15630925850442294041, 6094860341089270783),
  (`RhoFloor.Track100.isolation, 201, 782439459196733711, 10799657679477805568),
  (`RhoFloor.Track100.restricted_example, 216, 12295668699202071852, 9813612236828285161),
  (`RhoFloor.Track100.backSearch_correct, 604, 12799970834057594311, 4378303033265621301),
  (`RhoFloor.Track100.selector_equivalence, 1609, 17190347347956963264, 11926545444561272816),
  (`RhoFloor.Track100.selector_instance, 193, 13832308866061971505, 17167451005745356447),
  (`RhoFloor.Track100.middle_cut, 467, 17187775661970741594, 6446024790918984877),
  (`RhoFloor.Track100.legal_preliminary, 283, 14654708422523926002, 17321368302798585210),
  (`RhoFloor.Track100.short_scale, 301, 4736195131746305368, 3618511244469167180),
  (`RhoFloor.Track100.branch_savings, 476, 2315926204156099820, 13405640971400434450),
  (`RhoFloor.Track100.net_minimum, 429, 16458539576114214034, 3796370901015088376),
  (`RhoFloor.Track100.pad_decoder, 272, 15327766259609698344, 30360512492050360),
  (`RhoFloor.Track100.reverse_layers, 586, 16509683377091015983, 10850427407332767921),
  (`RhoFloor.Track100.short_witness, 725, 7898341622317613994, 2123438978052768917),
  (`RhoFloor.Track100.inversion_witness, 304, 8603005246254629146, 9894697465209137446),
  (`RhoFloor.Track100.schedule_embedding, 625, 1704519639391292218, 13379571503354541106),
  (`RhoFloor.Track100.zero_fill, 187, 15813986600044880870, 7824680175798670462),
  (`RhoFloor.Track100.switch_cancel, 239, 16815926484798623483, 11485707696212430690),
  (`RhoFloor.Track100.switch_expand, 313, 1066568090697033197, 11036938328251276980),
  (`RhoFloor.Track100.switch_capacity, 385, 3920267005130948047, 80713141918500910),
  (`RhoFloor.Track100.switch_det, 221, 11898959966383616301, 242544023377833761),
  (`RhoFloor.Track100.check_tail, 538, 2107562127336519230, 7550222854315628297),
  (`RhoFloor.Track100.light_count, 196, 10313351033274022419, 10994971604906359035),
  (`RhoFloor.Track100.check_examples, 189, 9234558606476325438, 6449604578951087308),
  (`RhoFloor.Track100.tail_instance, 280, 12704491362651517364, 11652980178445725945),
  (`RhoFloor.Track100.cubic_lift, 91, 8357382487529394212, 13179290970901605456),
  (`RhoFloor.Track100.cyclotomic_identity, 148, 3778805323730726506, 17045570650850109908),
  (`RhoFloor.Track100.planes_sum, 179, 6972883322528137285, 10713141208111381832),
  (`RhoFloor.Track100.character_exception, 267, 9012698566248468651, 3342531901167621229),
  (`RhoFloor.Track100.plane_translate, 227, 9345486801822491913, 16852405972380905081),
  (`RhoFloor.Track100.point_onto, 340, 5290507356613468690, 10016316582512661901),
  (`RhoFloor.Track100.common_syndrome, 243, 15182684642416994650, 14184400336676210039),
  (`RhoFloor.Track100.nonoverflow, 167, 6025637708884083457, 5619745401616247111),
  (`RhoFloor.Track100.greedy_checks, 252, 13158334745798133849, 345425773655735662),
  (`RhoFloor.Track100.light_union, 423, 15671940362164305280, 10596184974355213085),
  (`RhoFloor.Track100.stretched_tail, 181, 12590977833617965135, 17796684868062452812),
  (`RhoFloor.Track100.empirical_bias, 178, 15168816388443917795, 15127558301838725492),
  (`RhoFloor.Track100.tower_witness, 528, 7809139468396623142, 10430101880563233564),
  (`RhoFloor.Track100.cubic_onto, 290, 6921905919349564372, 18028611772986070031),
  (`RhoFloor.Track100.disjoint_rows, 167, 4139858920464442949, 8077660915359087495),
  (`RhoFloor.Track100.clean_transfer, 188, 8157446518289078445, 402342282705122396),
  (`RhoFloor.Track100.decoder_consequence, 390, 108229396410642096, 7183551613563072483),
  (`RhoFloor.Track100.transfer_example, 110, 12272379795983906721, 7463026217832615187),
  (`RhoFloor.Track100.through_points, 371, 10233762462190920986, 11343185650831389821),
  (`RhoFloor.Track100.split_history, 229, 17224752612957842030, 217982088512706784),
  (`RhoFloor.Track100.strip_suffix, 245, 7927992975461767702, 10166575010163454274),
  (`RhoFloor.Track100.two_point_bound, 261, 15300598250114316944, 15659241411309279485),
  (`RhoFloor.Track100.two_point_example, 183, 8677099916065319739, 2758163582962557551),
  (`RhoFloor.Track100.pack_blocks, 230, 14688210801080366208, 2079390603025318786),
  (`RhoFloor.Track100.uniform_polynomial, 1343, 8283041107827819937, 13370609098709025577),
  (`RhoFloor.Track100.finite_polynomial, 651, 1583412294295047165, 1522458970163725900),
  (`RhoFloor.Track100.avoid_example, 525, 225145730296034577, 11736307314610325815),
  (`RhoFloor.Track100.cut_instance, 240, 4109911765721866676, 9436405595355719946),
  (`RhoFloor.Track100.decoder_instance, 238, 14027501360164256777, 10906257473859050660),
  (`RhoFloor.Track100.short_cost_instance, 659, 967644131947849466, 14374433995869563709),
  (`RhoFloor.Track100.light_instance, 569, 3734880962882453512, 1776171514025159941),
  (`RhoFloor.Track100.noncube_example, 76, 13260142536376926782, 14487352663567848919)]

-- The fresh runtime environment lacks printer extensions. Both passes check the
-- pairing above. During elaboration also reproduce the exact text with notation.
private def signatures (render : Bool) : Lean.MetaM Unit := Lean.withOptions
    (fun opts => (opts.set `pp.maxSteps 500000).set `pp.deepTerms true) do
  let brief ← IO.FS.readFile "sketches/frontier_tracks/track100_seam19b_global_avoid_short_key_and_2p5n_involution/BRIEF.md"
  let [_, stdout] := brief.splitOn "### Verbatim stdout\n\n```text\n"
    | throwError "Missing signature block"
  let [recorded, _] := stdout.splitOn "\n```"
    | throwError "Missing end of signature record"
  let info ← Lean.getConstInfo `RhoFloor.Track100.track100_master_capstone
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
  unless count == 154 && count == typePins.size && remaining.isEmpty do throwError "Incomplete signature comparison"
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

private def cap := `RhoFloor.Track100.track100_master_capstone
private def umbrella := `RhoFloor.Frontier.Track100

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
  (`RhoFloor.Frontier.Track100, #[1, 0, 1, 1, 0, 1, 0]),
  (`RhoFloor.Frontier.Track100Avoid, #[12, 6, 18, 7, 0, 8, 6]),
  (`RhoFloor.Frontier.Track100Charts, #[11, 1, 12, 8, 0, 9, 1]),
  (`RhoFloor.Frontier.Track100Correction, #[2, 0, 2, 2, 0, 2, 0]),
  (`RhoFloor.Frontier.Track100Cyclotomic, #[2, 3, 5, 2, 0, 2, 3]),
  (`RhoFloor.Frontier.Track100Decoder, #[10, 2, 12, 10, 0, 10, 2]),
  (`RhoFloor.Frontier.Track100Directional, #[6, 7, 13, 4, 0, 5, 7]),
  (`RhoFloor.Frontier.Track100Existence, #[2, 8, 10, 2, 2, 2, 8]),
  (`RhoFloor.Frontier.Track100Field, #[9, 9, 18, 3, 0, 8, 8]),
  (`RhoFloor.Frontier.Track100Finite, #[7, 6, 13, 7, 1, 7, 6]),
  (`RhoFloor.Frontier.Track100Flags, #[4, 13, 17, 4, 1, 4, 12]),
  (`RhoFloor.Frontier.Track100Frontier, #[9, 4, 13, 9, 0, 9, 4]),
  (`RhoFloor.Frontier.Track100Gram, #[5, 3, 8, 5, 0, 5, 3]),
  (`RhoFloor.Frontier.Track100Grid, #[3, 6, 9, 3, 3, 3, 6]),
  (`RhoFloor.Frontier.Track100Guard, #[7, 13, 20, 6, 0, 6, 12]),
  (`RhoFloor.Frontier.Track100Isolation, #[10, 18, 28, 4, 4, 6, 17]),
  (`RhoFloor.Frontier.Track100Masks, #[7, 3, 10, 5, 1, 5, 3]),
  (`RhoFloor.Frontier.Track100Moore, #[8, 3, 11, 4, 0, 7, 3]),
  (`RhoFloor.Frontier.Track100Padding, #[11, 4, 15, 6, 0, 8, 4]),
  (`RhoFloor.Frontier.Track100Polynomial, #[5, 7, 12, 4, 0, 5, 7]),
  (`RhoFloor.Frontier.Track100Restricted, #[6, 13, 19, 5, 0, 5, 13]),
  (`RhoFloor.Frontier.Track100Selector, #[4, 1, 5, 3, 0, 3, 0]),
  (`RhoFloor.Frontier.Track100ShortKey, #[16, 24, 40, 11, 0, 12, 24]),
  (`RhoFloor.Frontier.Track100Switch, #[6, 1, 7, 4, 1, 5, 1]),
  (`RhoFloor.Frontier.Track100Tails, #[4, 7, 11, 4, 0, 4, 7]),
  (`RhoFloor.Frontier.Track100Tower, #[19, 4, 23, 15, 0, 17, 4]),
  (`RhoFloor.Frontier.Track100Transfer, #[4, 9, 13, 3, 2, 3, 8]),
  (`RhoFloor.Frontier.Track100TwoPoint, #[8, 23, 31, 5, 5, 5, 23]),
  (`RhoFloor.Frontier.Track100Uniform, #[3, 2, 5, 3, 0, 3, 2]),
  (`RhoFloor.Frontier.Track100Witnesses, #[7, 0, 7, 6, 0, 7, 0])]

private def audit (mods : Array Name) : MetaM Unit := do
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
  unless roots.size == 408 && distinctNames.size == 408 do throwError "Kernel inventory changed"
  unless capSeen && expected.size == 154 do throwError "Unexpected component count"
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

private def modules : IO (Array Name) := do
  let mut mods := #[]
  for entry in ← System.FilePath.readDir "RhoFloor/Frontier" do
    if entry.fileName.startsWith "Track100" && entry.fileName.endsWith ".lean" then
      mods := mods.push (Name.str `RhoFloor.Frontier (entry.fileName.dropEnd 5).toString)
  mods := mods.qsort fun a b => a.toString < b.toString
  return mods

def main : IO Unit := do
  Lean.initSearchPath (← Lean.findSysroot)
  let mods ← modules
  let imports := mods.map fun m => ({ module := m, importAll := true } : Lean.Import)
  let env ← Lean.importModules imports {} (trustLevel := 0) (level := .private)
  let checks : MetaM Unit := do signatures false; audit mods
  let _ ← checks.toIO { fileName := "Audit.lean", fileMap := default } { env := env }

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
  -- Reparse the actual declaration, so only whitespace and comments can
  -- separate its last token from this command.
  let some decl := declRangeExt.find? env `main | throwError "Missing main range"
  let start := (← getFileMap).ofPosition decl.range.pos
  let ctx : Parser.ParserModuleContext := { env, options := ← getOptions }
  let (_, afterMain, errs) := Parser.parseCommand input ctx { pos := start } {}
  unless !errs.hasErrors && afterMain.pos == pos do
    throwError "Audit must immediately follow main"
  let (_, state, errors) := Parser.parseCommand input ctx afterMain {}
  unless !errors.hasErrors && input.atEnd state.pos do
    throwError "Audit must be the final command"
  liftTermElabM do signatures true; audit (← modules)
  let locals := env.checked.get.constants.map₂.toList.map Prod.fst
  usedDefinitions env (Std.HashSet.ofList locals) `main
