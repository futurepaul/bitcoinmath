import Lean
import RhoFloor.Frontier.Track120

-- Dependency traversal and final parser check adapted from Tracks 103, 108, 111 and 117.
open Lean Meta Elab Command

run_cmd do
  if (← getFileMap).source.contains ("#ex" ++ "it") then
    throwError "Unexpected early exit"

private def umbrella := `RhoFloor.Frontier.Track120
private def cap := `RhoFloor.Track120.track120_master_capstone

private def inventory : Array (Name × Nat × Nat × UInt64) := #[
  (`RhoFloor.Frontier.Track120, 1, 0, 3362406123436844486),
  (`RhoFloor.Frontier.Track120Arms, 15, 4, 5234277235476893140),
  (`RhoFloor.Frontier.Track120Test0, 10, 5, 7169826630775307586),
  (`RhoFloor.Frontier.Track120Test1, 8, 4, 11625933467676293266),
  (`RhoFloor.Frontier.Track120Chains, 66, 63, 4499885547741950582),
  (`RhoFloor.Frontier.Track120Tables, 28, 6, 15703861348921557796),
  (`RhoFloor.Frontier.Track120Cuts, 17, 2, 13499927069761659059),
  (`RhoFloor.Frontier.Track120Forks, 17, 12, 852935954209773475),
  (`RhoFloor.Frontier.Track120Prices, 21, 7, 12860846319181086557),
  (`RhoFloor.Frontier.Track120Field, 28, 2, 9556205136640997905),
  (`RhoFloor.Frontier.Track120Cycle, 31, 11, 18085381915889971455),
  (`RhoFloor.Frontier.Track120Weights, 208, 180, 11477230403551019013),
  (`RhoFloor.Frontier.Track120Boundary, 25, 4, 10733941468671772426),
  (`RhoFloor.Frontier.Track120Prefix, 26, 6, 13740923060086819134),
  (`RhoFloor.Frontier.Track120Advice, 7, 1, 16024312421743431887),
  (`RhoFloor.Frontier.Track120Counting, 17, 9, 15542833306341687371),
  (`RhoFloor.Frontier.Track120Oracle, 44, 14, 9706534046599072896),
  (`RhoFloor.Frontier.Track120Projection, 17, 3, 8117043271335303674)]

private def pins : Array (Name × UInt64 × UInt64 × UInt64) := #[
  (`RhoFloor.Track120.encode_sites, 778570550397201452, 8230059845465798647, 1894874022),
  (`RhoFloor.Track120.chain_sound, 11135685215138679304, 17397910622247934494, 204989031),
  (`RhoFloor.Track120.reorder, 9957651420419618682, 9256771318897411172, 1927096919),
  (`RhoFloor.Track120.chain0, 4368008888045403452, 12349100176282424843, 603301351),
  (`RhoFloor.Track120.chain2, 8355720755298802585, 5944420280616779559, 3092400426),
  (`RhoFloor.Track120.chain3, 12434019458220430927, 3714213922790447385, 4106072769),
  (`RhoFloor.Track120.chain4, 794236361672971567, 9055609835165899919, 1828984220),
  (`RhoFloor.Track120.chain5, 12839777190015237916, 15141415389429655364, 58043807),
  (`RhoFloor.Track120.chain10, 14649579836195593983, 6110879130016258611, 2824168007),
  (`RhoFloor.Track120.chain21, 15635676478523744243, 13917832437899148147, 3546849293),
  (`RhoFloor.Track120.chain22, 10603269494611380024, 15825766618611958448, 4056027620),
  (`RhoFloor.Track120.chain25, 14758812540103068540, 6677256734517874113, 1629340125),
  (`RhoFloor.Track120.symmetric_chain, 5096120263337856143, 13279009505442724273, 2790604345),
  (`RhoFloor.Track120.no_chain, 2681507808700115155, 7122012230123564145, 1690511620),
  (`RhoFloor.Track120.signed_cells, 14670624549145202102, 7610587040930236222, 1791838380),
  (`RhoFloor.Track120.core_cells, 2208215477059152750, 11169353669597191507, 1012990380),
  (`RhoFloor.Track120.graft_cells, 11592758751895439834, 9879587575547283792, 572054483),
  (`RhoFloor.Track120.graft_congr, 2973666227775606935, 18254873872950591303, 2281332002),
  (`RhoFloor.Track120.unit_cells, 16283246000937597065, 12885033859756832006, 480563584),
  (`RhoFloor.Track120.rational_cells, 5712792803382817928, 3329243205260776587, 1395400744),
  (`RhoFloor.Track120.unit_g, 7737636248603347402, 17587584344843035451, 1259107059),
  (`RhoFloor.Track120.cuts5, 11042044752891168926, 17991138437439441642, 3086069329),
  (`RhoFloor.Track120.cover_conflict, 990869639746130859, 12408273538594542416, 2386006541),
  (`RhoFloor.Track120.no_product5, 3979388310302528758, 4416014658886615698, 722441881),
  (`RhoFloor.Track120.no_bridge5, 11505613516492878399, 17698872524586258152, 2600547397),
  (`RhoFloor.Track120.cuts4, 5016122953940720090, 13209665759235761684, 2255437083),
  (`RhoFloor.Track120.fool_product, 17806682072595803680, 7729943701188519229, 3294670547),
  (`RhoFloor.Track120.fool_count, 18336196700054988955, 17274894037298543820, 3881581153),
  (`RhoFloor.Track120.fork_generators, 7421501443800249284, 4955971035286975744, 2243252547),
  (`RhoFloor.Track120.fork_labels, 15764937945774544643, 9675628569211860311, 1291861227),
  (`RhoFloor.Track120.no_fork, 10615111880883876048, 6877462680100260094, 2494441459),
  (`RhoFloor.Track120.shifted_exclusion, 3931233646074375239, 14612662292459037046, 2230237702),
  (`RhoFloor.Track120.pair_exclusion, 810814524803203433, 1833562387019610455, 362470117),
  (`RhoFloor.Track120.star_exclusion, 12127785024346158571, 17725802565295336140, 333332088),
  (`RhoFloor.Track120.parity, 6699466892945182918, 9782829082784554663, 3424073389),
  (`RhoFloor.Track120.signed_min, 12003497631798840985, 7696209169864512417, 3259156630),
  (`RhoFloor.Track120.reduced_min, 18251718013158219865, 10037700280395447782, 1629840188),
  (`RhoFloor.Track120.price_transfer, 6882311909850253537, 15997099675901427500, 946927809),
  (`RhoFloor.Track120.field_cells, 13485504275147873742, 12799053116588759007, 2880607119),
  (`RhoFloor.Track120.root, 2437244580705887108, 3653410866672516409, 2112864956),
  (`RhoFloor.Track120.powers, 17556490778628197821, 8397353245918086123, 1255016350),
  (`RhoFloor.Track120.real_g, 2423873660311378056, 11069716025091782707, 133181825),
  (`RhoFloor.Track120.tensor_cells, 4378597405362146389, 12684508162744194263, 2528114154),
  (`RhoFloor.Track120.no_rational_root, 8876881297254699487, 12541527022857483896, 2586195285),
  (`RhoFloor.Track120.field_obstruction, 5086972198470292998, 6293319254700825390, 1428760055),
  (`RhoFloor.Track120.viable_of_slices, 7251319856749620774, 1599105317014818200, 2156028850),
  (`RhoFloor.Track120.triple_catalog, 15961518390086605340, 12815130618753065473, 1351335396),
  (`RhoFloor.Track120.positive_mon, 1138686395583497614, 5167735083054760347, 1338337567),
  (`RhoFloor.Track120.singleton_clash, 2486425697763075686, 719561727277401406, 3032968746),
  (`RhoFloor.Track120.clash_sound, 7344316120784177037, 813151347920064075, 1437832588),
  (`RhoFloor.Track120.no_rational_cycle, 15569855525190371970, 14926728880570622110, 2585833460),
  (`RhoFloor.Track120.rank_one, 10229908384009938922, 2099332047343484382, 996770185),
  (`RhoFloor.Track120.absorb_rank_one, 9914514558968937615, 5349650726338637166, 2866818202),
  (`RhoFloor.Track120.opposite_zero, 783693458598333318, 16112252786796584077, 3991369371),
  (`RhoFloor.Track120.rational_transfer, 5067393572088747353, 9282779816997654842, 2784611053),
  (`RhoFloor.Track120.nonsingular_columns, 3633869445679667787, 9951352147328298115, 2220335535),
  (`RhoFloor.Track120.five_colors, 8460777437712940507, 628935261549788528, 4116666476),
  (`RhoFloor.Track120.shortened_double, 11614112603068178633, 3866657520635147871, 1964540369),
  (`RhoFloor.Track120.incidence_witness, 221262421124654231, 15399138825812799837, 1124920505),
  (`RhoFloor.Track120.mixed_cut, 12438632061241231502, 11700009612042827410, 1740472470),
  (`RhoFloor.Track120.mixed_chains, 5478791656262367447, 16597693177905630617, 4053343702),
  (`RhoFloor.Track120.power_floor, 5281517923218725309, 3958018624087694321, 2176248825),
  (`RhoFloor.Track120.power_minima, 12736274215314942659, 2592646216846530530, 3067638227),
  (`RhoFloor.Track120.top_sum, 4373896403329302095, 6071994704237551822, 2148679425),
  (`RhoFloor.Track120.order_stat, 14801585379339108109, 3692262358247461719, 3477982016),
  (`RhoFloor.Track120.strict_gap, 7242483891016338649, 12931082663617044462, 2432009103),
  (`RhoFloor.Track120.first_passage, 16014068290525552384, 6437787386548957200, 2654796547),
  (`RhoFloor.Track120.estimate_sum, 15241871064963386769, 16308058916775635984, 1071338949),
  (`RhoFloor.Track120.passage_exists, 9707868443398488108, 13270356855004797381, 3948687695),
  (`RhoFloor.Track120.exact_selection, 4441046567799483140, 11815805829397979264, 2425993176),
  (`RhoFloor.Track120.polynomial_ambiguity, 12003503366149385065, 3315517828339603894, 3494276075),
  (`RhoFloor.Track120.unit_count, 15364868784362981144, 3915781877686387499, 1869884573),
  (`RhoFloor.Track120.no_enabled, 16350525609317684379, 12273073355323431716, 404587959),
  (`RhoFloor.Track120.local_first_iff, 17941760555864803869, 6033285284090631095, 1187782908),
  (`RhoFloor.Track120.ambiguity_unit, 4008069461124961326, 9053993470703125272, 3089627082),
  (`RhoFloor.Track120.nearest_advice, 9545498885842685782, 15980153482201395869, 1528808583),
  (`RhoFloor.Track120.cramer_advice, 18014938922032537000, 10585761282221443604, 2455916362),
  (`RhoFloor.Track120.exp_contraction, 16186402113396112266, 17841277790211533541, 1450052041),
  (`RhoFloor.Track120.simultaneous_estimates, 2237372627138154028, 1159230177986707115, 1603338062),
  (`RhoFloor.Track120.tie_order, 13177421035925517141, 15098041880808785942, 632544763),
  (`RhoFloor.Track120.unit_budget, 14031874477286960940, 14957288396959138636, 952539066),
  (`RhoFloor.Track120.polynomial_dimension, 16653658431139039913, 17699874904019891529, 230428094),
  (`RhoFloor.Track120.shattered, 907978727842135039, 11771586465230665892, 2120440853),
  (`RhoFloor.Track120.missing_pattern, 17330723553824345000, 15073773848780769886, 3134312772),
  (`RhoFloor.Track120.check_choose, 3432369270381343703, 867464896601684783, 827152574),
  (`RhoFloor.Track120.random_checks, 12593374605312253085, 5308662764985279244, 2277306205),
  (`RhoFloor.Track120.union_quarter, 11218182548332567260, 2588379830177664972, 2814411640),
  (`RhoFloor.Track120.fiber_product, 4837252705704817990, 558441164360695772, 3874098478),
  (`RhoFloor.Track120.increasing, 1611949700052305880, 12736971973744009771, 1045451837),
  (`RhoFloor.Track120.shrink_query, 11939687202982636372, 7528931776975143609, 568593965),
  (`RhoFloor.Track120.answer_iff, 14610167527964763001, 17463530657770163256, 4065843549),
  (`RhoFloor.Track120.unique_witness, 674891786497466458, 1589136156221927153, 2535193712),
  (`RhoFloor.Track120.raw_fiber, 6623092961366956021, 14704580420974697511, 775436944),
  (`RhoFloor.Track120.signed_literal, 15320076291963294015, 8042047913415773714, 2941583287),
  (`RhoFloor.Track120.floor_length, 14051494773872731406, 8135191867519794636, 1130366223),
  (`RhoFloor.Track120.length_cap, 3694239856290532951, 4084088271384232661, 3060136923),
  (`RhoFloor.Track120.expansion, 5651410298527928182, 732262103366276658, 2155044178),
  (`RhoFloor.Track120.restart, 6776423565379273816, 7542133544815209685, 1004075973),
  (`RhoFloor.Track120.shared_list_failure, 6357238358128970514, 9031926320452979424, 2042553101),
  (`RhoFloor.Track120.rounds, 14346164647973751355, 10689082513521256260, 2134848895),
  (`RhoFloor.Track120.fresh_round, 3380477167694590655, 8578332526711583228, 672367661),
  (`RhoFloor.Track120.restore_rows, 13549963110710897598, 17262143448793594790, 1700890659),
  (`RhoFloor.Track120.recover_batches, 9396698046163011223, 10804233489723422035, 1602464112),
  (`RhoFloor.Track120.projection_bound, 14075871414505672386, 18203901368756243005, 3326622139),
  (`RhoFloor.Track120.batch_margin, 11852112977183913378, 9324946396857231070, 2323778271),
  (`RhoFloor.Track120.protected_probability, 3816722480286225197, 12656609488880528008, 2034995903),
  (`RhoFloor.Track120.protected_finish, 17952057536138412888, 17909924090938670680, 3591237249),
  (`RhoFloor.Track120.discovery, 12080398936067339749, 16628951716573665624, 3339916857),
  (`RhoFloor.Track120.posterior, 15739616392752935739, 8555227848528606568, 2243149925),
  (`RhoFloor.Track120.posterior_product, 4700548026757506415, 9124056552145719641, 3030817528),
  (`RhoFloor.Track120.one_oracle, 1393459034577175376, 13419828928342196514, 1605776496)]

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
  let expected := if roots == #[cap] then 27902 else 27951
  unless seen.size == expected do throw (IO.userError s!"Unexpected closure size {seen.size}")
  if printText then IO.println s!"Closure {seen.size} constants, assumptions {base.qsort Name.lt}"

private def checkProof (printText : Bool) (env : Environment) (source : Std.HashSet Name) : MetaM Unit := do
  let some ci := env.checked.get.constants.find? cap | throwError "Missing master"
  let some body := ci.value? true | throwError "Missing master body"
  unless hash ci.type == 2827511402 && hash body == 3220944369 do throwError "Master changed"
  let doc ← IO.FS.readFile "sketches/frontier_tracks/track120_seam26b_ratio_3_real_rat_unit_gaps_and_poly_ambig/TRACK120_BRIEF.md"
  let [_, tail] := doc.splitOn "## Ordered signatures\n\n```text\n" | throwError "Missing signatures"
  let [block, _] := tail.splitOn "\n```" | throwError "Signature terminator"
  let lines := (block.splitOn "\n").toArray
  unless lines.size == pins.size && source.size == pins.size && pins.size == 111 do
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
    if (`RhoFloor.Track120).isPrefixOf (privateToUserName n) && !names.contains n then
      throwError "Outside inventory {n}"
  for (n,ci) in env.checked.get.constants.map₂.toList do
    match ci with
    | .defnInfo _ | .thmInfo _ | .inductInfo _ | .ctorInfo _ | .recInfo _ | .quotInfo _ => pure ()
    | _ => throwError "Unexpected local declaration {n}"
  unless mods.size == 18 && numPrivate == 333 && roots.size == 586 && names.size == 586 && names.contains cap do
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
  unless hash (String.Pos.Raw.extract source 0 pos) == 8708937826254812430 do
    throwError "Audit preamble changed"
