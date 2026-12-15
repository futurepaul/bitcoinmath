import Lean

open Lean Meta

def components : Array Name := #[
  `RhoFloor.Track76.Fourier.Circuit.acyclic,
  `RhoFloor.Track76.Fourier.Circuit.local_gate,
  `RhoFloor.Track76.Fourier.Circuit.scalar_shifts,
  `RhoFloor.Track76.Matus.ray_poly,
  `RhoFloor.Track76.Matus.ray_orders,
  `RhoFloor.Track76.Matus.mix_info,
  `RhoFloor.Track76.Matus.mix_poly,
  `RhoFloor.Track76.Matus.order_minimum,
  `RhoFloor.Track76.Obstruction.all_directed,
  `RhoFloor.Track76.Obstruction.twisted,
  `RhoFloor.Track76.Obstruction.determinant,
  `RhoFloor.Track76.Obstruction.no_identity,
  `RhoFloor.Track76.Obstruction.twisted_transfer,
  `RhoFloor.Track76.Obstruction.obstruction,
  `RhoFloor.Track76.Butterfly.geometry,
  `RhoFloor.Track76.Butterfly.phase_collision,
  `RhoFloor.Track76.Butterfly.mux_zero,
  `RhoFloor.Track76.Butterfly.linear_eight,
  `RhoFloor.Track76.Cages.heawood_geometry,
  `RhoFloor.Track76.Cages.tutte_geometry,
  `RhoFloor.Track76.Cages.tutte_cube,
  `RhoFloor.Track76.Cages.tutte_demand,
  `RhoFloor.Track76.Cages.tutte_extremizer,
  `RhoFloor.Track76.Cages.heawood_load,
  `RhoFloor.Track76.Cages.tutte_load,
  `RhoFloor.Track76.Cages.cage_rates,
  `RhoFloor.Track76.Cages.heawood_latency,
  `RhoFloor.Track76.Cages.tutte_latency,
  `RhoFloor.Track76.Cages.tutte_one_part,
  `RhoFloor.Track76.Cuts.flux,
  `RhoFloor.Track76.Cuts.hoffman,
  `RhoFloor.Track76.Cuts.complement,
  `RhoFloor.Track76.Cuts.cut_necessary,
  `RhoFloor.Track76.Cuts.bcs_iff,
  `RhoFloor.Track76.Cuts.mediant,
  `RhoFloor.Track76.Cuts.cut_cone_min,
  `RhoFloor.Track76.Fano.flag_audit,
  `RhoFloor.Track76.Fano.edge_audit,
  `RhoFloor.Track76.Fano.balanced,
  `RhoFloor.Track76.Fano.fano_min,
  `RhoFloor.Track76.Fano.fano_cut,
  `RhoFloor.Track76.Fano.fano_tight,
  `RhoFloor.Track76.Finite.potential,
  `RhoFloor.Track76.Finite.petersen_primal,
  `RhoFloor.Track76.Finite.petersen_dual,
  `RhoFloor.Track76.Finite.petersen_cut,
  `RhoFloor.Track76.Finite.planar_flow,
  `RhoFloor.Track76.Finite.k23_flow,
  `RhoFloor.Track76.Finite.missing_flow,
  `RhoFloor.Track76.Finite.full_flow,
  `RhoFloor.Track76.Finite.gaps,
  `RhoFloor.Track76.Fourier.transitive,
  `RhoFloor.Track76.Fourier.orthogonal,
  `RhoFloor.Track76.Fourier.glue_identity,
  `RhoFloor.Track76.Fourier.inverse,
  `RhoFloor.Track76.Fourier.dft_shift,
  `RhoFloor.Track76.Fourier.hadamard_shift,
  `RhoFloor.Track76.Geometry.near,
  `RhoFloor.Track76.Geometry.unique,
  `RhoFloor.Track76.Code.quiet_shell,
  `RhoFloor.Track76.Code.advance,
  `RhoFloor.Track76.Code.finish,
  `RhoFloor.Track76.Code.direct_sum,
  `RhoFloor.Track76.Ports.Relation.hybrid,
  `RhoFloor.Track76.Ports.Relation.hybrid_cut,
  `RhoFloor.Track76.Ports.LinearND.vertex_gluing,
  `RhoFloor.Track76.Ports.LinearND.zero_edges,
  `RhoFloor.Track76.Ports.LinearND.test_injective,
  `RhoFloor.Track76.Ports.LinearND.intra_part,
  `RhoFloor.Track76.Code.hops,
  `RhoFloor.Track76.Code.separate,
  `RhoFloor.Track76.Code.overlap,
  `RhoFloor.Track76.Code.congestion,
  `RhoFloor.Track76.Code.Budget.total,
  `RhoFloor.Track76.Code.shortest_path,
  `RhoFloor.Track76.Code.parity_protected,
  `RhoFloor.Track76.Code.sub_wraparound,
  `RhoFloor.Track76.Ports.LinearND.linear_cut,
  `RhoFloor.Track76.Matus.odd_master,
  `RhoFloor.Track76.Matus.even_master,
  `RhoFloor.Track76.Matus.odd_sub,
  `RhoFloor.Track76.Matus.even_sub,
  `RhoFloor.Track76.Matus.common_nonneg,
  `RhoFloor.Track76.Matus.fixed,
  `RhoFloor.Track76.Matus.odd_copy,
  `RhoFloor.Track76.Matus.even_copy,
  `RhoFloor.Track76.Matus.alternating,
  `RhoFloor.Track76.Matus.all_s,
  `RhoFloor.Track76.Reversal.partners_size,
  `RhoFloor.Track76.Reversal.third_size,
  `RhoFloor.Track76.Reversal.double_count,
  `RhoFloor.Track76.Reversal.bypass_load,
  `RhoFloor.Track76.Reversal.terminal_load,
  `RhoFloor.Track76.Reversal.pair_cut,
  `RhoFloor.Track76.Code.trace,
  `RhoFloor.Track76.Code.punctured,
  `RhoFloor.Track76.Code.masked,
  `RhoFloor.Track76.Code.mask_agree,
  `RhoFloor.Track76.Code.quiet_branch,
  `RhoFloor.Track76.Matus.tight1,
  `RhoFloor.Track76.Matus.tight3,
  `RhoFloor.Track76.Matus.tight_test,
  `RhoFloor.Track76.Matus.feasible,
  `RhoFloor.Track76.Matus.attains_v1,
  `RhoFloor.Track76.Matus.attains_v3,
  `RhoFloor.Track76.Transcript.polymatroid,
  `RhoFloor.Track76.Transcript.cut_markov,
  `RhoFloor.Track76.Transcript.source_budget,
  `RhoFloor.Track76.Transcript.violation,
  `RhoFloor.Track76.Rates.metric_bound,
  `RhoFloor.Track76.Rates.petersen_upper,
  `RhoFloor.Track76.Rates.nd_rates,
  `RhoFloor.Track76.Reversal.Node.reversals,
  `RhoFloor.Track76.Reversal.Node.extra,
  `RhoFloor.Track76.Reversal.Node.mixer_cut,
  `RhoFloor.Track76.Reversal.isolated,
  `RhoFloor.Track76.Reversal.mixer_improvement,
  `RhoFloor.Track76.Reversal.mixer_upper,
  `RhoFloor.Track76.Reversal.cascade,
  `RhoFloor.Track76.Reversal.third,
  `RhoFloor.Track76.Reversal.overload,
  `RhoFloor.Track76.Reversal.cascade_limit,
  `RhoFloor.Track76.Reversal.zigzag,
  `RhoFloor.Track76.Reversal.square,
  `RhoFloor.Track76.Reversal.join_squares,
  `RhoFloor.Track76.Reversal.ladder_upper,
  `RhoFloor.Track76.Routing.private_slots,
  `RhoFloor.Track76.Routing.attainable,
  `RhoFloor.Track76.Shannon.nine_terms,
  `RhoFloor.Track76.Shannon.directional,
  `RhoFloor.Track76.Shannon.planar_pde,
  `RhoFloor.Track76.Shannon.pde_rows,
  `RhoFloor.Track76.Shannon.pde_feasible,
  `RhoFloor.Track76.Shannon.peel,
  `RhoFloor.Track76.Spectral.projective,
  `RhoFloor.Track76.Spectral.order_nine,
  `RhoFloor.Track76.Spectral.centered,
  `RhoFloor.Track76.Spectral.exact_spectrum,
  `RhoFloor.Track76.Spectral.tutte_cut,
  `RhoFloor.Track76.Subdivision.avoids_leaves,
  `RhoFloor.Track76.Subdivision.padding,
  `RhoFloor.Track76.Subdivision.whole_path,
  `RhoFloor.Track76.Subdivision.scale_minimum,
  `RhoFloor.Track76.Subdivision.ratio,
  `RhoFloor.Track76.KM.schur,
  `RhoFloor.Track76.KM.reverse,
  `RhoFloor.Track76.KM.principal,
  `RhoFloor.Track76.KM.algebraic_cut,
  `RhoFloor.Track76.Matus.vamos_rows,
  `RhoFloor.Track76.Matus.vamos_dual,
  `RhoFloor.Track76.Matus.symmetric_upper,
  `RhoFloor.Track76.Matus.asymmetric_upper,
  `RhoFloor.Track76.Matus.ingleton_limits,
  `RhoFloor.Track76.Matus.v1_sharp,
  `RhoFloor.Track76.Matus.v3_decreasing,
  `RhoFloor.Track76.Matus.v1_limit,
  `RhoFloor.Track76.Matus.v3_limit]

def leaves (t v : Expr) : Nat → MetaM (Array Expr)
  | 0 => throwError "conjunction too deep"
  | n+1 => do
    if v.isAppOfArity `And.intro 4 then
      return (← leaves t.appFn!.appArg! v.appFn!.appArg! n) ++ (← leaves t.appArg! v.appArg! n)
    return #[t]

def checkComponents : MetaM Unit := do
  let cap ← getConstInfo `RhoFloor.Track76.track76_master_capstone
  let some value := cap.value? true | throwError "capstone proof unavailable"
  let xs ← leaves cap.type value 64
  unless xs.size == components.size do throwError "wrong leaf count {xs.size}"
  let refs := value.getUsedConstants
  for x in xs, n in components do
    let th ← getConstInfo n
    unless th.isTheorem && refs.contains n do throwError "missing proof {n}"
    unless ← isDefEq x th.type do throwError "type mismatch {n}"
  IO.println s!"isDefEq={xs.size}/{components.size}, direct proof references={xs.size}"

def auditClosure (env : Environment) (roots : Array Name) : IO Unit := do
  let mut stack := roots
  let mut seen : Std.HashSet Name := {}
  let mut found : Std.HashSet Name := {}
  for _ in [:20000000] do
    let some n := stack.back? | break
    stack := stack.pop
    if seen.contains n then continue
    seen := seen.insert n
    let some c := env.checked.get.constants.find? n | throw <| IO.userError s!"missing {n}"
    match c with
    | .defnInfo _ | .opaqueInfo _ | .thmInfo _ | .ctorInfo _ | .recInfo _
    | .inductInfo _ | .quotInfo _ => pure ()
    | _ =>
      unless [`propext, `Classical.choice, `Quot.sound].contains n do
        throw <| IO.userError s!"unexpected assumption {n}"
      found := found.insert n
    for d in c.getUsedConstantsAsSet do
      if !seen.contains d then stack := stack.push d
  unless stack.isEmpty do throw <| IO.userError "incomplete traversal"
  IO.println s!"closure={seen.size}, assumptions={found.toList.mergeSort Name.lt}"

def main : IO Unit := do
  initSearchPath (← findSysroot)
  let dir : System.FilePath := "RhoFloor/Frontier"
  let files := (← dir.readDir).filter fun e =>
    e.fileName.startsWith "Track76" && e.fileName.endsWith ".lean"
  let names := (files.map fun e => Name.str `RhoFloor.Frontier
    (e.fileName.dropEnd 5).toString).qsort Name.lt
  let imports : Array Import := names.map fun n => { module := n, importAll := true }
  let env := (← importModules imports {} (trustLevel := 0) (level := .private)).setExporting false
  let mut roots := #[]
  let mut priv := 0
  let mut thms := 0
  for m in names do
    let some idx := env.getModuleIdx? m | throw <| IO.userError s!"missing {m}"
    let md := env.header.moduleData[idx]!
    let p := (md.constNames.filter isPrivateName).size
    let t := (md.constants.filter ConstantInfo.isTheorem).size
    roots := roots ++ md.constNames
    priv := priv + p
    thms := thms + t
    IO.println s!"{m} {md.constNames.size-p} {p} {t}"
  IO.println s!"modules={names.size}, all={roots.size}, public={roots.size-priv}, private={priv}, theorem constants={thms}"
  auditClosure env roots
  let _ ← checkComponents.toIO { fileName := "Audit.lean", fileMap := default } { env }
