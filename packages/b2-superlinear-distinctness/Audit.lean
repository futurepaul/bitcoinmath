import Solution
import Lean

/-!
# Verification & Axiom Audit (`Audit`)

Run directly after building `Challenge` and `Solution`:
  `lake env lean -DwarningAsError=true Audit.lean`
(Do **not** rely on a cached `lake build Audit`, because dynamic `Lean.importModules` loads
`Challenge` outside Lake's static module dependency graph.)

Mechanically verifies:
1. `#print axioms` on `listBits_maxDistinctnessW_le` and every headline theorem in `Solution`
   prints subsets of `{propext, Classical.choice, Quot.sound}` — zero `sorryAx`, zero
   `Lean.ofReduceBool`, and zero custom axioms.
2. Whole-module and transitive-closure audit (`Lean.importModules` on `Challenge` vs. `Solution`):
   - Enforces **root locality** and an **explicit Mathlib4 import allowlist**: all 8 headline
     theorems and 18 public roots must be defined directly in module `Challenge`, every direct
     import of `Challenge` must lie in `Init` or `Mathlib`, and every transitive module in
     `Challenge`'s environment must be `Challenge` or belong to the pinned Lean/Mathlib4
     dependency roots (`Init`, `Std`, `Lean`, `Mathlib`, `Batteries`, `Qq`, `Aesop`,
     `ProofWidgets`, `ImportGraph`, `LeanSearchClient`, `Plausible`).
   - Scans **every** declaration in module `Challenge` (including unused and private declarations):
     rejects any `.axiomInfo` or `.opaqueInfo`, rejects any `@[implemented_by]` or `@[extern]`
     override in `Challenge` or any `Solution`, `B2SuperlinearDistinctness.*`, or `OAI.*` module, and checks
     that every non-headline definition and helper theorem in `Challenge` (traversing theorem
     proofs via `value? (allowOpaque := true)`) depends only on
     `{propext, Classical.choice, Quot.sound}` inside `Challenge` itself.
   - Verifies that **every** non-private, non-headline declaration in `Challenge` (including
     generated auxiliaries such as `B2Program.eval._f`, matchers, constructors, recursors, and
     helper lemmas) matches `Solution` in kind, universe parameters, alpha-structural `Expr` +
     `BinderInfo` equality on types and `.defnInfo` bodies (ignoring binder names and `mdata`
     annotations), and inductive/constructor/recursor metadata and reduction rules.
   - Verifies that no private `Challenge`-local constant is referenced in any headline theorem
     statement or reachable `Challenge` definition type/body (preventing private-helper escape
     hatches).
   - Verifies all 8 headline theorems match between `Challenge` and `Solution` in universe
     parameters and alpha-structural `Expr` + `BinderInfo` statement equality (ignoring binder
     names and `mdata` annotations), and that their proofs in `Solution` depend only on
     `{propext, Classical.choice, Quot.sound}`.
-/

#print axioms B2SuperlinearDistinctness.listBits_maxDistinctnessW_le
#print axioms B2SuperlinearDistinctness.elementDistinctness_b2_size_superlinear
#print axioms B2SuperlinearDistinctness.paddedDistinctness_b2_size_superlinear_all_n
#print axioms B2SuperlinearDistinctness.paddedDistinctness_b2_size_beats_every_linear_constant
#print axioms B2SuperlinearDistinctness.batchElementDistinctnessAnd_b2_size_superlinear
#print axioms B2SuperlinearDistinctness.batchElementDistinctness_b2_size_superlinear
#print axioms B2SuperlinearDistinctness.elementDistinctness_b2_size_upper_bound
#print axioms B2SuperlinearDistinctness.paddedDistinctness_b2_size_upper_bound
#print axioms B2SuperlinearDistinctness.paddedDistinctness_nonconstant

open Lean Elab Command in
private def exprExactEq : Expr → Expr → Bool
  | .bvar i, .bvar j => i == j
  | .fvar i, .fvar j => i == j
  | .mvar i, .mvar j => i == j
  | .sort u, .sort v => u == v
  | .const n₁ us₁, .const n₂ us₂ => n₁ == n₂ && us₁ == us₂
  | .app f₁ a₁, .app f₂ a₂ => exprExactEq f₁ f₂ && exprExactEq a₁ a₂
  | .lam _ t₁ b₁ bi₁, .lam _ t₂ b₂ bi₂ =>
      bi₁ == bi₂ && exprExactEq t₁ t₂ && exprExactEq b₁ b₂
  | .forallE _ t₁ b₁ bi₁, .forallE _ t₂ b₂ bi₂ =>
      bi₁ == bi₂ && exprExactEq t₁ t₂ && exprExactEq b₁ b₂
  | .letE _ t₁ v₁ b₁ nd₁, .letE _ t₂ v₂ b₂ nd₂ =>
      nd₁ == nd₂ && exprExactEq t₁ t₂ && exprExactEq v₁ v₂ && exprExactEq b₁ b₂
  | .lit l₁, .lit l₂ => l₁ == l₂
  | .mdata _ e₁, e₂ => exprExactEq e₁ e₂
  | e₁, .mdata _ e₂ => exprExactEq e₁ e₂
  | .proj t₁ i₁ s₁, .proj t₂ i₂ s₂ => t₁ == t₂ && i₁ == i₂ && exprExactEq s₁ s₂
  | _, _ => false

open Lean Elab Command in
private def collectEnvAxioms (env : Environment) (root : Name) : Array Name := Id.run do
  let mut visited : Std.HashSet Name := {}
  let mut axioms : Array Name := #[]
  let mut stack : Array Name := #[root]
  while !stack.isEmpty do
    let nm := stack.back!
    stack := stack.pop
    if visited.contains nm then
      continue
    visited := visited.insert nm
    match env.find? nm with
    | none => pure ()
    | some (.axiomInfo _) => axioms := axioms.push nm
    | some ci =>
        for dep in ci.type.getUsedConstants do
          stack := stack.push dep
        if let some val := ci.value? (allowOpaque := true) then
          for dep in val.getUsedConstants do
            stack := stack.push dep
  return axioms

open Lean Elab Command in
#eval show CommandElabM Unit from do
  let envS ← getEnv
  let envC ← importModules #[{ module := `Challenge }] {}
  let some challengeModIdx := envC.getModuleIdx? `Challenge
    | throwError "Failed to resolve module index for Challenge"
  -- 0. Enforce explicit allowlist on Challenge direct imports and transitive dependency modules
  let allowedDirectRoots : List Name := [`Init, `Mathlib]
  let allowedTransitiveRoots : List Name := [
    `Challenge, `Init, `Std, `Lean, `Mathlib, `Batteries, `Qq, `Aesop,
    `ProofWidgets, `ImportGraph, `LeanSearchClient, `Plausible
  ]
  for imp in envC.header.moduleData[challengeModIdx.toNat]!.imports do
    if !allowedDirectRoots.contains imp.module.getRoot then
      throwError "Disallowed direct import in Challenge: {imp.module}"
  for m in envC.header.moduleNames do
    if !allowedTransitiveRoots.contains m.getRoot then
      throwError "Disallowed transitive module in Challenge dependency graph: {m}"
  let allowedAxioms : List Name := [`propext, `Classical.choice, `Quot.sound]
  let headlineTheorems : List Name := [
    `B2SuperlinearDistinctness.elementDistinctness_b2_size_superlinear,
    `B2SuperlinearDistinctness.paddedDistinctness_b2_size_superlinear_all_n,
    `B2SuperlinearDistinctness.paddedDistinctness_b2_size_beats_every_linear_constant,
    `B2SuperlinearDistinctness.batchElementDistinctnessAnd_b2_size_superlinear,
    `B2SuperlinearDistinctness.batchElementDistinctness_b2_size_superlinear,
    `B2SuperlinearDistinctness.elementDistinctness_b2_size_upper_bound,
    `B2SuperlinearDistinctness.paddedDistinctness_b2_size_upper_bound,
    `B2SuperlinearDistinctness.paddedDistinctness_nonconstant
  ]
  let publicRoots : List Name := [
    `B2SuperlinearDistinctness.B2Op,
    `B2SuperlinearDistinctness.B2Wire,
    `B2SuperlinearDistinctness.B2Gate,
    `B2SuperlinearDistinctness.B2Program,
    `B2SuperlinearDistinctness.B2Circuit,
    `B2SuperlinearDistinctness.B2Program.eval,
    `B2SuperlinearDistinctness.B2Program.trace,
    `B2SuperlinearDistinctness.B2Circuit.eval,
    `B2SuperlinearDistinctness.listBits,
    `B2SuperlinearDistinctness.record,
    `B2SuperlinearDistinctness.elementDistinctness,
    `B2SuperlinearDistinctness.maxDistinctnessWAux,
    `B2SuperlinearDistinctness.maxDistinctnessW,
    `B2SuperlinearDistinctness.listBits_maxDistinctnessW_le,
    `B2SuperlinearDistinctness.paddedDistinctness,
    `B2SuperlinearDistinctness.batchSlice,
    `B2SuperlinearDistinctness.batchElementDistinctness,
    `B2SuperlinearDistinctness.batchElementDistinctnessAnd
  ]
  -- 1. Enforce root locality for all 8 headline theorems and 18 public roots
  for nm in headlineTheorems ++ publicRoots do
    if envC.getModuleIdxFor? nm != some challengeModIdx then
      throwError "Root declaration {nm} is not defined directly in Challenge!"
  -- 2. Check all 8 headline theorems (exact BinderInfo statement match + Solution axioms)
  let mut defQueue : Array Name := #[]
  for nm in headlineTheorems do
    let some ciC := envC.find? nm
      | throwError "Missing headline theorem in Challenge: {nm}"
    let some ciS := envS.find? nm
      | throwError "Missing headline theorem in Solution: {nm}"
    match ciC, ciS with
    | .thmInfo _, .thmInfo _ => pure ()
    | _, _ => throwError "Headline declaration {nm} is not a theorem in both Challenge and Solution"
    if ciC.levelParams != ciS.levelParams then
      throwError "Universe parameter mismatch for headline theorem {nm}"
    if !exprExactEq ciC.type ciS.type then
      throwError "Statement type (or binder info) mismatch between Challenge and Solution for {nm}"
    let axs ← Lean.collectAxioms nm
    for ax in axs do
      if !allowedAxioms.contains ax then
        throwError "Disallowed foundation {ax} used by headline theorem {nm} in Solution!"
    for dep in ciC.type.getUsedConstants do
      defQueue := defQueue.push dep
  for nm in publicRoots do
    defQueue := defQueue.push nm
  -- 3. Check no private Challenge constant appears in headline statements or reachable definitions
  let mut visitedDef : Std.HashSet Name := {}
  while !defQueue.isEmpty do
    let nm := defQueue.back!
    defQueue := defQueue.pop
    if visitedDef.contains nm then
      continue
    visitedDef := visitedDef.insert nm
    if headlineTheorems.contains nm then
      continue
    if envC.getModuleIdxFor? nm != some challengeModIdx then
      continue
    if Lean.isPrivateName nm then
      throwError "Private Challenge-local constant {nm} referenced in audited statement/definition closure!"
    if let some ciC := envC.find? nm then
      for dep in ciC.type.getUsedConstants do
        defQueue := defQueue.push dep
      match ciC with
      | .defnInfo dC =>
          for dep in dC.value.getUsedConstants do
            defQueue := defQueue.push dep
      | .inductInfo ivC =>
          for c in ivC.ctors do defQueue := defQueue.push c
          defQueue := defQueue.push (mkRecName nm)
      | .recInfo rC =>
          for ruleC in rC.rules do
            for dep in ruleC.rhs.getUsedConstants do
              defQueue := defQueue.push dep
      | _ => pure ()
  -- 4. Scan EVERY constant in Solution, B2SuperlinearDistinctness.*, and OAI.* for overrides
  for idx in [:envS.header.moduleNames.size] do
    let m := envS.header.moduleNames[idx]!
    if m == `Solution || m == `B2SuperlinearDistinctness || m == `OAI ||
        m.getRoot == `B2SuperlinearDistinctness || m.getRoot == `OAI then
      for nm in envS.header.moduleData[idx]!.constNames do
        if (Lean.Compiler.getImplementedBy? envS nm).isSome then
          throwError "Forbidden @[implemented_by] override in Solution module {m} on {nm}"
        if Lean.isExtern envS nm then
          throwError "Forbidden @[extern] attribute in Solution module {m} on {nm}"
  -- 5. Scan EVERY constant declared in module Challenge (including unused & private constants)
  let modData := envC.header.moduleData[challengeModIdx.toNat]!
  let mut checkedAll : Nat := 0
  let mut matchedNonPrivate : Nat := 0
  for nm in modData.constNames do
    checkedAll := checkedAll + 1
    if (Lean.Compiler.getImplementedBy? envC nm).isSome then
      throwError "Forbidden @[implemented_by] override in Challenge on {nm}"
    if Lean.isExtern envC nm then
      throwError "Forbidden @[extern] attribute in Challenge on {nm}"
    let some ciC := envC.find? nm
      | throwError "Missing Challenge-local constant in Challenge: {nm}"
    match ciC with
    | .axiomInfo _ =>
        throwError "Forbidden custom axiom declared in Challenge: {nm}"
    | .opaqueInfo _ =>
        throwError "Forbidden opaque declaration in Challenge: {nm}"
    | _ => pure ()
    if headlineTheorems.contains nm then
      continue
    -- Check axioms inside Challenge itself for every non-headline def/thm (even private/unused)
    match ciC with
    | .defnInfo _ | .thmInfo _ =>
        for ax in collectEnvAxioms envC nm do
          if !allowedAxioms.contains ax then
            throwError "Disallowed foundation {ax} used by Challenge declaration {nm}!"
    | _ => pure ()
    -- Private auto-generated equation lemmas (_private.Challenge.0.*.eq_*) are module-prefixed;
    -- we already verified above that none is referenced in any headline statement or definition body.
    if Lean.isPrivateName nm then
      continue
    matchedNonPrivate := matchedNonPrivate + 1
    let some ciS := envS.find? nm
      | throwError "Missing Challenge-local constant in Solution: {nm}"
    if ciC.levelParams != ciS.levelParams then
      throwError "Universe parameter mismatch for {nm}"
    if !exprExactEq ciC.type ciS.type then
      throwError "Type (or binder info) mismatch for {nm}"
    match ciC, ciS with
    | .defnInfo dC, .defnInfo dS =>
        if !exprExactEq dC.value dS.value then
          throwError "Definition value (or binder info) mismatch for {nm}"
        if dC.safety != dS.safety then
          throwError "Definition safety mismatch for {nm}"
        for ax in collectEnvAxioms envS nm do
          if !allowedAxioms.contains ax then
            throwError "Disallowed foundation {ax} used by Solution definition {nm}!"
    | .thmInfo _, .thmInfo _ =>
        let axsS ← Lean.collectAxioms nm
        for ax in axsS do
          if !allowedAxioms.contains ax then
            throwError "Disallowed foundation {ax} used by Solution helper theorem {nm}!"
    | .inductInfo ivC, .inductInfo ivS =>
        if ivC.numParams != ivS.numParams || ivC.numIndices != ivS.numIndices ||
            ivC.all != ivS.all || ivC.ctors != ivS.ctors ||
            ivC.isRec != ivS.isRec || ivC.isUnsafe != ivS.isUnsafe ||
            ivC.isReflexive != ivS.isReflexive then
          throwError "Inductive metadata mismatch for {nm}"
    | .ctorInfo cC, .ctorInfo cS =>
        if cC.induct != cS.induct || cC.cidx != cS.cidx ||
            cC.numParams != cS.numParams || cC.numFields != cS.numFields ||
            cC.isUnsafe != cS.isUnsafe then
          throwError "Constructor metadata mismatch for {nm}"
    | .recInfo rC, .recInfo rS =>
        if rC.all != rS.all || rC.numParams != rS.numParams ||
            rC.numIndices != rS.numIndices || rC.numMotives != rS.numMotives ||
            rC.numMinors != rS.numMinors || rC.k != rS.k ||
            rC.isUnsafe != rS.isUnsafe || rC.rules.length != rS.rules.length then
          throwError "Recursor metadata mismatch for {nm}"
        for (ruleC, ruleS) in rC.rules.zip rS.rules do
          if ruleC.ctor != ruleS.ctor || ruleC.nfields != ruleS.nfields ||
              !exprExactEq ruleC.rhs ruleS.rhs then
            throwError "Recursor rule mismatch for {nm} on ctor {ruleC.ctor}"
    | _, _ =>
        throwError "Declaration kind mismatch between Challenge and Solution for {nm}"
  logInfo m!"Audit OK: scanned all {checkedAll} declarations in Challenge (root locality and Mathlib4 import allowlist verified, zero @[implemented_by]/@[extern] overrides, zero custom axioms/opaques, zero private constants in statement/definition closure), matched all {matchedNonPrivate} non-private non-headline Challenge declarations and all 8 headline theorem statements up to alpha-structural Expr + BinderInfo equality (ignoring binder names and mdata) against Solution, and verified foundations lie in \{propext, Classical.choice, Quot.sound}."
