import Lean
import RhoFloor.Frontier.Track99

-- Proof order, rendered length, BRIEF signature hash and explicit kernel type hash.
-- Hash the derived Expr constructor representation (including universes, implicit
-- arguments and instances) because the cached Expr hash has only 32 bits.
private def typePins : Array (Lean.Name × Nat × UInt64 × UInt64) := #[
  (`RhoFloor.Track99.wedge_trial, 175, 13227352508757751169, 5697122166542368263),
  (`RhoFloor.Track99.kernel_trial, 380, 534562627421966088, 11223765378898655472),
  (`RhoFloor.Track99.tensor_trial, 92, 6181150617148112289, 5615664219088608614),
  (`RhoFloor.Track99.tensor_bias_trial, 81, 13258942237159191883, 2538521311969489876),
  (`RhoFloor.Track99.history_trial, 111, 2505727048741237815, 8615323542069839519),
  (`RhoFloor.Track99.adaptive_trial, 76, 4439226212663420819, 12067471586168636415),
  (`RhoFloor.Track99.edit_trial, 136, 17743133200616602472, 18387294664321795589),
  (`RhoFloor.Track99.leaf_trial, 144, 11170209452821674696, 4251549485147817495),
  (`RhoFloor.Track99.charge_trial, 78, 14629484951718246581, 18339527705716514545),
  (`RhoFloor.Track99.cover_trial, 305, 13665642861538722366, 3748189014174672556),
  (`RhoFloor.Track99.block_trial, 60, 913322594013548823, 5529772957696343084),
  (`RhoFloor.Track99.circuit_factor, 156, 6955781800067646476, 2039158256917340410),
  (`RhoFloor.Track99.resistant_full, 172, 3065668009834454883, 8236761456566567322),
  (`RhoFloor.Track99.circuit_threshold, 194, 2315581549723063055, 4840347569462992874),
  (`RhoFloor.Track99.circuit_infimum, 576, 6917806452311144790, 4082008628429124291),
  (`RhoFloor.Track99.circuit_witness, 128, 8509569190351493417, 15032277814300448552),
  (`RhoFloor.Track99.quadratic_translate, 358, 9717513345192340252, 11014899854272768693),
  (`RhoFloor.Track99.translation_average, 204, 3028025619445809709, 14888185365741401263),
  (`RhoFloor.Track99.average_hit, 213, 12455133414391681334, 2929718811142703330),
  (`RhoFloor.Track99.hereditary_ratio, 388, 1294292153436467749, 3225196084243152702),
  (`RhoFloor.Track99.cover_lower, 281, 224740256380663407, 16139178287008360212),
  (`RhoFloor.Track99.greedy_cover, 313, 1751013476710553795, 12632917294967923323),
  (`RhoFloor.Track99.radius_one, 382, 2496935718568816801, 547971396112399646),
  (`RhoFloor.Track99.cover_examples, 265, 10352577042019353915, 10345632894916827677),
  (`RhoFloor.Track99.high_degree_circuit, 972, 3351398318374360688, 6178042819302215008),
  (`RhoFloor.Track99.cubic_bill, 87, 18245748041501974665, 15835655902625784869),
  (`RhoFloor.Track99.cubic_all_flats, 239, 8649158181108763792, 14637559245513103013),
  (`RhoFloor.Track99.finite_flat_bank, 299, 8853416873136919630, 18104932773851117599),
  (`RhoFloor.Track99.phase_add, 134, 11588029345172216340, 17949109416295812176),
  (`RhoFloor.Track99.linear_character, 240, 4458354591482644947, 8666636918217192823),
  (`RhoFloor.Track99.bilinear_bias, 283, 905588039972396727, 14143317388631618919),
  (`RhoFloor.Track99.fourier_indicator, 315, 9712077254445100806, 4929705595425907306),
  (`RhoFloor.Track99.low_rank_count, 229, 10777451075931331005, 5065375973714198105),
  (`RhoFloor.Track99.fourier_split, 282, 8980413626651846926, 18199114952503805584),
  (`RhoFloor.Track99.product_readout, 365, 12041977238732995470, 16335821692967350961),
  (`RhoFloor.Track99.triple_readout, 408, 4868604155899979637, 8235915081837496072),
  (`RhoFloor.Track99.endpoint_selector, 101, 18248335802208567621, 14348625679492938191),
  (`RhoFloor.Track99.all_flats, 676, 16141534827975530349, 9532932062672747400),
  (`RhoFloor.Track99.fourier_example, 227, 11187640198427204475, 12551068398193873739),
  (`RhoFloor.Track99.leading_union, 221, 16540845618948039354, 10323224705974180334),
  (`RhoFloor.Track99.leading_coefficient, 308, 5398480186820617896, 18397018020085167395),
  (`RhoFloor.Track99.deficiency_mono, 209, 13481835533483535734, 10680924522574363451),
  (`RhoFloor.Track99.overlapping_candidates, 125, 3561237691999664939, 7821974954024665655),
  (`RhoFloor.Track99.distinct_extensions, 244, 6401170613575935084, 11645545428587561257),
  (`RhoFloor.Track99.deficient_failure, 276, 2761798975576758226, 4080370622899268356),
  (`RhoFloor.Track99.union_count, 350, 2681253718898124222, 15499035492658916659),
  (`RhoFloor.Track99.pivot_growth, 407, 5691784563270331333, 11116718421234411619),
  (`RhoFloor.Track99.selector_span, 345, 12308724529117443549, 8801065526201943243),
  (`RhoFloor.Track99.growth_example, 184, 6366312552534005220, 6584050540793754741),
  (`RhoFloor.Track99.active_pattern, 125, 9249010153118166795, 9288703615130789776),
  (`RhoFloor.Track99.check_bias, 108, 15915566699507542000, 16954068635532134305),
  (`RhoFloor.Track99.check_product, 136, 11033906110525818689, 6213927853948249199),
  (`RhoFloor.Track99.prefix_bound, 251, 10539190195844139076, 15114548710732721924),
  (`RhoFloor.Track99.late_moment, 303, 9941075859798268290, 11178383769180813447),
  (`RhoFloor.Track99.adaptive_completion, 310, 16787633668797537444, 16212097811387827105),
  (`RhoFloor.Track99.horizontal_stack, 393, 10833855909114846416, 14054852397740329846),
  (`RhoFloor.Track99.exposure_bound, 231, 16412247494121409734, 6090472785925760882),
  (`RhoFloor.Track99.exposure_subsets, 263, 14676993869191757773, 14690613179467231370),
  (`RhoFloor.Track99.history_examples, 274, 13373123303577014499, 15957112123750691083),
  (`RhoFloor.Track99.polar_mixture, 271, 10823492763826913000, 4014623069956721945),
  (`RhoFloor.Track99.mixture_sum, 455, 3535949807860403972, 9691994131957336874),
  (`RhoFloor.Track99.deterministic_bank, 608, 17355564156656910182, 15675370428249218589),
  (`RhoFloor.Track99.bank_example, 209, 2170099296990777350, 11699663555550805713),
  (`RhoFloor.Track99.pairing_cover, 264, 10642898014573482015, 14332391417013902623),
  (`RhoFloor.Track99.even_moment, 500, 22075705260013611, 5388713030282022621),
  (`RhoFloor.Track99.moment_constants, 118, 1087522208967004946, 5910060611935050548),
  (`RhoFloor.Track99.fourth_union, 187, 4639483372777554964, 11077584298857918959),
  (`RhoFloor.Track99.eighth_resistance, 250, 8071757168417720832, 13777179685032149844),
  (`RhoFloor.Track99.fit_correlation, 98, 13148225408420685449, 12949349797080854000),
  (`RhoFloor.Track99.small_fiber_examples, 241, 13876026891894270898, 8889620604833883072),
  (`RhoFloor.Track99.full_lookup, 298, 7259792652293928415, 6013722717936488559),
  (`RhoFloor.Track99.stacked_rank, 879, 11594405297554994160, 5848004909865350775),
  (`RhoFloor.Track99.common_kernel, 463, 14556482361628236793, 6641441506342602165),
  (`RhoFloor.Track99.rank_subadditive, 384, 4907447615561444896, 1802664679096452804),
  (`RhoFloor.Track99.low_rank_coset, 572, 2036740972976468881, 9857762367796390706),
  (`RhoFloor.Track99.triangular_inverse, 171, 630025380809465960, 13097318300314079669),
  (`RhoFloor.Track99.designated_edge, 99, 7592430727486843862, 9803948636548766555),
  (`RhoFloor.Track99.tilted_period, 280, 16353254372625190239, 11822218346975638256),
  (`RhoFloor.Track99.period_examples, 221, 18104983694720693250, 1529650183427773545),
  (`RhoFloor.Track99.paired_pinning, 302, 14019017453192879743, 10747666227488753414),
  (`RhoFloor.Track99.paired_affine, 297, 16390481004318763635, 10725681676060738114),
  (`RhoFloor.Track99.gauss_eliminate, 167, 710219461069607318, 16302974729811172393),
  (`RhoFloor.Track99.pin_dimension, 240, 17907305803233667190, 3702704180449152636),
  (`RhoFloor.Track99.explicit_upper, 219, 6995760904274811906, 745862779013567647),
  (`RhoFloor.Track99.residual_codimension, 142, 17599762346435487190, 6608920089837235305),
  (`RhoFloor.Track99.edit_tiling, 341, 9735700138876630410, 962631227765720487),
  (`RhoFloor.Track99.leaf_cover, 306, 1219964430944211594, 14307356630145977043),
  (`RhoFloor.Track99.exponent_squeeze, 154, 4543539215436914461, 13964727258382134291),
  (`RhoFloor.Track99.leaf_exponents, 270, 12147643922303765330, 4501993359404302849),
  (`RhoFloor.Track99.asymmetric_charge, 188, 4918535798092873073, 281634932992453516),
  (`RhoFloor.Track99.rejection_gap, 172, 2725829556803068704, 9737039602075046392),
  (`RhoFloor.Track99.pin_examples, 187, 14696432266297540748, 3541624138876265761),
  (`RhoFloor.Track99.inactive_weight, 147, 11463200670048077966, 7683482432204424446),
  (`RhoFloor.Track99.log_margin, 74, 7343796256200619325, 13069070634724778522),
  (`RhoFloor.Track99.decay_margin, 85, 9383275513279933082, 4158877174376062532),
  (`RhoFloor.Track99.greedy_invariance, 183, 2502662278214242722, 2240230974593814832),
  (`RhoFloor.Track99.greedy_choice, 311, 15313253285718426031, 16994534000504175569),
  (`RhoFloor.Track99.greedy_trajectory, 327, 11135631160903764753, 9982781393295802670),
  (`RhoFloor.Track99.small_potential, 165, 10628431082103214086, 6138963904157293879),
  (`RhoFloor.Track99.character_agreement, 247, 12510283223466100917, 16657229986884718713),
  (`RhoFloor.Track99.grouping_lower, 105, 1798972974333004775, 5037211409701760726),
  (`RhoFloor.Track99.product_bill, 131, 4389496762362442980, 9804574484976109510),
  (`RhoFloor.Track99.cross_block, 246, 1124088983635186382, 16250617410584093304),
  (`RhoFloor.Track99.potential_examples, 275, 2600043314400232977, 14889364592856295408),
  (`RhoFloor.Track99.pivot_rank, 392, 441186574694250799, 6101965756873471677),
  (`RhoFloor.Track99.restricted_products, 667, 499635746725103499, 66301389070198179),
  (`RhoFloor.Track99.polar_square, 327, 18238204923282572841, 18431792086112471024),
  (`RhoFloor.Track99.match_expansion, 416, 11186336481693316195, 3464037536518152587),
  (`RhoFloor.Track99.block_rank, 403, 5995747366535322702, 1165872928740771782),
  (`RhoFloor.Track99.rank_examples, 156, 13229201052851284739, 10912439591606603121),
  (`RhoFloor.Track99.light_masks, 566, 6154848519798644481, 7235549659207405006),
  (`RhoFloor.Track99.triple_collision, 594, 16938311848594351227, 9534426679511455542),
  (`RhoFloor.Track99.triple_union, 500, 12059309291574783287, 6492909094483082855),
  (`RhoFloor.Track99.rank_collision_example, 117, 9602726057721606539, 10008135386410078441),
  (`RhoFloor.Track99.chain_decay, 170, 10173659513823080769, 3418130902103959668),
  (`RhoFloor.Track99.discarded_mass, 242, 6728247158377396168, 17934326305273564804),
  (`RhoFloor.Track99.separate_column, 161, 620358823398605519, 7332877521369970208),
  (`RhoFloor.Track99.tensor_contraction, 277, 15768041383844781266, 13385865582822279149),
  (`RhoFloor.Track99.tensor_bias, 212, 16194912766405688971, 10569547504239585559),
  (`RhoFloor.Track99.twisted_blocks, 245, 8771001415789603084, 14091296063078040891),
  (`RhoFloor.Track99.tensor_examples, 152, 5683615616095557932, 9308947418401871155),
  (`RhoFloor.Track99.derivative_edits, 213, 13221932217142270960, 10859811758215704532),
  (`RhoFloor.Track99.paired_anchors, 242, 7721021317667462538, 5229200747470163761),
  (`RhoFloor.Track99.anchor_average, 134, 4956917236948700501, 5505315166835227148),
  (`RhoFloor.Track99.edit_transfer, 287, 5409221750531921725, 10356241670715075098),
  (`RhoFloor.Track99.tilt_dimension, 238, 418735536722391100, 5344566825678882326),
  (`RhoFloor.Track99.half_lower, 150, 9114433844602873755, 865726749471682678),
  (`RhoFloor.Track99.period_necessity, 216, 7293060081246107593, 3387882498957806483),
  (`RhoFloor.Track99.period_infimum, 495, 16322514059501525812, 8687119557463273850),
  (`RhoFloor.Track99.half_example, 96, 4168419833875402973, 5772765643598820071),
  (`RhoFloor.Track99.edit_example, 214, 13940923003754296973, 14899996939204603311),
  (`RhoFloor.Track99.wire_add, 244, 11769892719703053709, 2782550097835801795),
  (`RhoFloor.Track99.wire_input, 227, 1206231374627046873, 7498236834719641934),
  (`RhoFloor.Track99.gate_split, 458, 1252959441479817796, 8554186382501038777),
  (`RhoFloor.Track99.common_tree, 482, 8890488794794077087, 3324932473772793969),
  (`RhoFloor.Track99.joint_leaf_bound, 506, 9003752257259339417, 7189090057785230817),
  (`RhoFloor.Track99.tree_example, 172, 15377080089880948256, 4825121783665443736),
  (`RhoFloor.Track99.pair_entry, 215, 16939313431857688436, 3612483399345333508),
  (`RhoFloor.Track99.exceptional_cap, 413, 7496882989507673543, 9769520538698157361),
  (`RhoFloor.Track99.wedge_seeding, 388, 3906540452271851766, 10894493982304481358),
  (`RhoFloor.Track99.wedge_example, 85, 5110367495637951027, 1768511308337747788),
  (`RhoFloor.Track99.cubic_flat_witness, 138, 288950073984585562, 13290026701710575531),
  (`RhoFloor.Track99.all_flats_witness, 291, 10550111205278411077, 7586434239319445404),
  (`RhoFloor.Track99.seeding_growth_witness, 186, 1304064928211200638, 15551208154130493476),
  (`RhoFloor.Track99.coset_witness, 205, 16593669194639044800, 4557893768347756582),
  (`RhoFloor.Track99.readout_witness, 156, 16685264487972430215, 16054326312766635937),
  (`RhoFloor.Track99.stack_witness, 149, 5455526016429031707, 15633593733125251315),
  (`RhoFloor.Track99.late_witness, 130, 17220402499892174580, 9416492454452124552),
  (`RhoFloor.Track99.moment_witness, 135, 4891135500009544938, 2494647410037994871),
  (`RhoFloor.Track99.moment_resistance_witness, 154, 10979578168423003352, 11146734354144103248),
  (`RhoFloor.Track99.tree_witness, 313, 2724869249308846905, 4930972290261658939),
  (`RhoFloor.Track99.exponent_witness, 82, 10471408874938643733, 9938091587526225343),
  (`RhoFloor.Track99.covering_witness, 94, 14096822640959311565, 18196874859038120901)]

-- The fresh runtime environment lacks printer extensions. Both passes check the
-- pairing above. During elaboration also reproduce the exact text with notation.
private def signatures (render : Bool) : Lean.MetaM Unit := Lean.withOptions
    (fun opts => (opts.set `pp.maxSteps 500000).set `pp.deepTerms true) do
  let brief ← IO.FS.readFile "sketches/frontier_tracks/track99_seam19a_period_threshold_pinning_grouping/BRIEF.md"
  let [_, stdout] := brief.splitOn "### Verbatim stdout\n\n```text\n"
    | throwError "Missing signature block"
  let [recorded, _] := stdout.splitOn "\n```"
    | throwError "Missing end of signature record"
  let info ← Lean.getConstInfo `RhoFloor.Track99.track99_master_capstone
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
  unless count == 153 && count == typePins.size && remaining.isEmpty do throwError "Incomplete signature comparison"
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

private def cap := `RhoFloor.Track99.track99_master_capstone
private def umbrella := `RhoFloor.Frontier.Track99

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
  (`RhoFloor.Frontier.Track99, #[1, 0, 1, 1, 0, 1, 0]),
  (`RhoFloor.Frontier.Track99Checks, #[11, 0, 11, 11, 0, 11, 0]),
  (`RhoFloor.Frontier.Track99Circuit, #[13, 7, 20, 5, 0, 9, 7]),
  (`RhoFloor.Frontier.Track99Cover, #[10, 3, 13, 8, 1, 9, 3]),
  (`RhoFloor.Frontier.Track99Flats, #[10, 1, 11, 4, 0, 7, 1]),
  (`RhoFloor.Frontier.Track99Fourier, #[13, 6, 19, 11, 0, 12, 6]),
  (`RhoFloor.Frontier.Track99Growth, #[14, 11, 25, 10, 0, 11, 11]),
  (`RhoFloor.Frontier.Track99History, #[10, 5, 15, 10, 0, 10, 5]),
  (`RhoFloor.Frontier.Track99Mixture, #[9, 10, 19, 4, 1, 7, 10]),
  (`RhoFloor.Frontier.Track99Moments, #[7, 5, 12, 7, 0, 7, 5]),
  (`RhoFloor.Frontier.Track99Periods, #[13, 5, 18, 9, 0, 12, 5]),
  (`RhoFloor.Frontier.Track99Pinning, #[16, 6, 22, 13, 0, 13, 6]),
  (`RhoFloor.Frontier.Track99Potential, #[16, 1, 17, 12, 0, 15, 1]),
  (`RhoFloor.Frontier.Track99Rank, #[6, 1, 7, 6, 0, 6, 1]),
  (`RhoFloor.Frontier.Track99Readout, #[4, 4, 8, 4, 0, 4, 4]),
  (`RhoFloor.Frontier.Track99Tensor, #[7, 9, 16, 7, 0, 7, 9]),
  (`RhoFloor.Frontier.Track99Threshold, #[11, 11, 22, 10, 0, 10, 11]),
  (`RhoFloor.Frontier.Track99Tree, #[10, 6, 16, 6, 0, 6, 6]),
  (`RhoFloor.Frontier.Track99Wedge, #[11, 10, 21, 4, 2, 10, 10]),
  (`RhoFloor.Frontier.Track99Witnesses, #[12, 2, 14, 12, 0, 12, 2])]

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
  unless roots.size == 307 && distinctNames.size == 307 do throwError "Kernel inventory changed"
  unless capSeen && expected.size == 153 do throwError "Unexpected component count"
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
    if entry.fileName.startsWith "Track99" && entry.fileName.endsWith ".lean" then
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
  let (_, state, errors) := Parser.parseCommand input { env := ← getEnv, options := ← getOptions } { pos } {}
  unless !errors.hasErrors && input.atEnd state.pos do
    throwError "Audit must be the final command"
  liftTermElabM do signatures true; audit (← modules)
  let locals := env.checked.get.constants.map₂.toList.map Prod.fst
  usedDefinitions env (Std.HashSet.ofList locals) `main
