module

public import Solution
meta import Lean

/-!
Compare the standalone `Challenge` interface with the verified `Solution` environment
and audit all axioms of every shared definition, instance, model theorem, and headline theorem.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

#print axioms EllipticWeil.elliptic_expSum_sharp_weil_eta_ne_zero
#print axioms EllipticWeil.elliptic_expSum_sharp_weil_eta_eq_zero
#print axioms EllipticWeil.cofactor_one_expSum_sharp_weil
#print axioms EllipticWeil.nist_type_a_neg3_expSum_sharp_weil
#print axioms EllipticWeil.secp256k1_expSum_sharp_weil_eta_ne_zero
#print axioms EllipticWeil.secp256k1_expSum_sharp_weil_eta_eq_zero
#print axioms EllipticWeil.secp256k1_expSum_sharp_weil
#print axioms EllipticWeil.p521_expSum_sharp_weil

open Lean Elab Command in
#eval show CommandElabM Unit from do
  let envS ← getEnv
  let envC ← Lean.importModules #[{ module := `Challenge }] {}
  let allowedAxioms : List Name := [`propext, `Quot.sound, `Classical.choice]
  let theorems : List Name := [
    `EllipticWeil.elliptic_expSum_sharp_weil_eta_ne_zero,
    `EllipticWeil.elliptic_expSum_sharp_weil_eta_eq_zero,
    `EllipticWeil.cofactor_one_expSum_sharp_weil,
    `EllipticWeil.nist_type_a_neg3_expSum_sharp_weil,
    `EllipticWeil.secp256k1_expSum_sharp_weil_eta_ne_zero,
    `EllipticWeil.secp256k1_expSum_sharp_weil_eta_eq_zero,
    `EllipticWeil.secp256k1_expSum_sharp_weil,
    `EllipticWeil.p521_expSum_sharp_weil
  ]
  let defs : List Name := [
    `EllipticWeil.shortWeierstrass,
    `EllipticWeil.affPointX,
    `EllipticWeil.affPointY,
    `EllipticWeil.fieldFrobTrace,
    `EllipticWeil.twistedEllipticCharSum,
    `EllipticWeil.twistedEllipticSumSeq,
    `EllipticWeil.powModFuel,
    `EllipticWeil.factorProd,
    `EllipticWeil.secp256k1_p,
    `EllipticWeil.secp256k1_n,
    `EllipticWeil.secp256k1_Gx,
    `EllipticWeil.secp256k1_Gy,
    `EllipticWeil.instFactSecp256k1PPrime,
    `EllipticWeil.instNeZeroSecp256k1N,
    `EllipticWeil.secp256k1_curve,
    `EllipticWeil.secp256k1_affCurve,
    `EllipticWeil.secp256k1_G,
    `EllipticWeil.p521_p,
    `EllipticWeil.p521_a,
    `EllipticWeil.p521_b,
    `EllipticWeil.p521_n,
    `EllipticWeil.p521_Gx,
    `EllipticWeil.p521_Gy,
    `EllipticWeil.instFactP521PPrime,
    `EllipticWeil.instNeZeroP521N,
    `EllipticWeil.p521_curve,
    `EllipticWeil.p521_affCurve,
    `EllipticWeil.p521_G
  ]
  let modelThms : List Name := [
    `EllipticWeil.secp256k1_p_prime,
    `EllipticWeil.secp256k1_n_ne_zero,
    `EllipticWeil.secp256k1_curve_Δ_ne_zero,
    `EllipticWeil.secp256k1_G_equation,
    `EllipticWeil.secp256k1_G_nonsingular,
    `EllipticWeil.secp256k1_G_ne_zero,
    `EllipticWeil.p521_p_prime,
    `EllipticWeil.p521_n_ne_zero,
    `EllipticWeil.p521_curve_Δ_ne_zero,
    `EllipticWeil.p521_G_equation,
    `EllipticWeil.p521_G_nonsingular,
    `EllipticWeil.p521_G_ne_zero
  ]
  let checkAxioms (nm : Name) : CommandElabM Unit := do
    for ax in ← Lean.collectAxioms nm do
      unless allowedAxioms.contains ax do
        throwError "Disallowed foundation {ax} used by {nm} in Solution"
  let checkAxiomsIn (env : Environment) (label : String) (nm : Name) : CommandElabM Unit := do
    let axs ← withoutModifyingEnv do
      setEnv env
      Lean.collectAxioms nm
    for ax in axs do
      unless allowedAxioms.contains ax do
        throwError "Disallowed foundation {ax} used by {nm} in {label}"
  for nm in defs do
    let some ciC := envC.find? nm
      | throwError "Missing definition in Challenge: {nm}"
    let some ciS := envS.find? nm
      | throwError "Missing definition in Solution: {nm}"
    unless ciC.levelParams == ciS.levelParams && ciC.type == ciS.type do
      throwError "Universe parameters or type differ for definition {nm}"
    unless ciC.value? == ciS.value? do
      throwError "Kernel expression differs for definition {nm}"
    checkAxioms nm
    checkAxiomsIn envC "Challenge" nm
  for nm in modelThms do
    let some thmC := envC.find? nm
      | throwError "Missing model theorem in Challenge: {nm}"
    let some thmS := envS.find? nm
      | throwError "Missing model theorem in Solution: {nm}"
    unless thmC.levelParams == thmS.levelParams && thmC.type == thmS.type do
      throwError "Universe parameters or type differ for model theorem {nm}"
    checkAxioms nm
    checkAxiomsIn envC "Challenge" nm
  for nm in theorems do
    let some thmC := envC.find? nm
      | throwError "Missing theorem in Challenge: {nm}"
    let some thmS := envS.find? nm
      | throwError "Missing theorem in Solution: {nm}"
    unless thmC.levelParams == thmS.levelParams && thmC.type == thmS.type do
      throwError "Universe parameters or statement type differ for theorem {nm}"
    checkAxioms nm
  logInfo "Audit OK: all 28 Challenge definitions/instances and 12 model theorems match Solution identically with zero sorryAx in Challenge definitions, all 8 headline theorems match Solution identically, and all audited Solution foundations lie strictly in {propext, Classical.choice, Quot.sound}."
