import Lean

/-!
# Whole-Repo Kernel-Hygiene & `import all` Axiom Audit Tool (`lake exe axioms`)

Audits the `RhoFloor` Lean 4 library in a single pass:
1. Dynamically discovers `RhoFloor.lean` and all `RhoFloor/**/*.lean` modules on disk
   (or audits explicit CLI-specified module names).
2. Loads all target modules via `Lean.importModules` with `importAll := true` and
   `OLeanLevel.private` so BOTH public and `private` declarations from Lean `module`
   files have their full kernel bodies exposed.
3. Walks the true kernel `ConstantInfo` dependency graph with a shared cache to verify
   that EVERY declaration uses ONLY the 3 standard Lean axioms:
   `[propext, Classical.choice, Quot.sound]`.
4. Runs a comment-aware, string-aware source scan across the target `.lean` files for
   banned tokens (`sorry`, `admit`, `axiom`, `native_decide`, `unsafe`, `partial`, `opaque`,
   `extern`, `implemented_by`).

Usage:
  lake env lean --run scripts/Axioms.lean [OPTIONS] [ModuleName ...]
  lake exe axioms [OPTIONS] [ModuleName ...]

Options:
  --fast, --skip-scan   Skip the source banned-token scan
  -h, --help            Show this help message
-/

namespace RhoFloorAudit

open Lean

/-- The only axioms permitted anywhere in `RhoFloor`. -/
def allowedAxioms : Array Name :=
  #[`propext, `Classical.choice, `Quot.sound]

def isAllowedAxiom (ax : Name) : Bool :=
  allowedAxioms.contains ax

/-- Banned standalone code tokens in `RhoFloor` source files. -/
def bannedTokens : Array String :=
  #["sorry", "admit", "axiom", "native_decide", "unsafe", "partial", "opaque",
    "extern", "implemented_by"]

def isBannedToken (tok : String) : Bool :=
  bannedTokens.contains tok

/-- Parse a dotted module name string like `"RhoFloor.ConcreteCircuitPush6"` into a `Lean.Name`. -/
def parseModuleName (s : String) : Name :=
  let cleaned :=
    if s.endsWith ".lean" then (s.dropEnd 5).toString else s
  let parts := cleaned.splitOn "." |>.flatMap (fun p => p.splitOn "/")
  parts.foldl (init := Name.anonymous) fun acc part =>
    if part.isEmpty then acc else Name.str acc part

/-- Convert a module name like `` `RhoFloor.ConcreteCircuitPush6 `` to its source file path. -/
def moduleNameToPath (modName : Name) : System.FilePath :=
  let comps := modName.components.map (fun c => c.toString)
  match comps with
  | [] => System.FilePath.mk ""
  | first :: rest =>
    let rel := rest.foldl (init := first) fun acc seg => acc ++ "/" ++ seg
    System.FilePath.mk (rel ++ ".lean")

/-- Recursively discover `.lean` files under `dir` (bounded by fuel to avoid `partial`). -/
def collectLeanFilesAux (fuel : Nat) (dir : System.FilePath) (prefixMod : Name) :
    IO (Array (Name × System.FilePath)) := do
  match fuel with
  | 0 => return #[]
  | fuel' + 1 =>
    if !(← dir.pathExists) then
      return #[]
    let entries ← dir.readDir
    let sorted := entries.qsort fun a b => a.fileName < b.fileName
    let mut acc : Array (Name × System.FilePath) := #[]
    for entry in sorted do
      let fname := entry.fileName
      let fullPath := entry.path
      if ← fullPath.isDir then
        let subMod := Name.str prefixMod fname
        let subFiles ← collectLeanFilesAux fuel' fullPath subMod
        acc := acc ++ subFiles
      else if fname.endsWith ".lean" then
        let stem := (fname.dropEnd 5).toString
        let modName := Name.str prefixMod stem
        acc := acc.push (modName, fullPath)
    return acc

/-- Dynamically discover `RhoFloor.lean` and all `RhoFloor/**/*.lean` modules, sorted alphabetically. -/
def discoverRhoFloorModules : IO (Array (Name × System.FilePath)) := do
  let mut result : Array (Name × System.FilePath) := #[]
  let rootPath : System.FilePath := System.FilePath.mk "RhoFloor.lean"
  if ← rootPath.pathExists then
    result := result.push (`RhoFloor, rootPath)
  let subFiles ← collectLeanFilesAux 16 (System.FilePath.mk "RhoFloor") `RhoFloor
  result := result ++ subFiles
  return result.qsort fun a b => a.1.toString < b.1.toString

/-! ### Comment-Aware, String-Aware Source Banned-Token Scanner -/

structure TokenHit where
  file : System.FilePath
  line : Nat
  token : String

/-- Scan a Lean source file string for standalone banned code tokens, ignoring `--` line
comments, nested `/- ... -/` block comments, `"..."` string literals, and `'...'` char literals. -/
def scanSourceForBannedTokens (file : System.FilePath) (input : String) : Array TokenHit := Id.run do
  let mut hits : Array TokenHit := #[]
  let mut pos : String.Pos.Raw := 0
  let mut line : Nat := 1
  let mut blockDepth : Nat := 0
  let maxSteps := input.utf8ByteSize + 1
  for _ in [:maxSteps] do
    if h : pos.atEnd input then
      break
    else
      let c := pos.get' input h
      let nextPos := pos.next' input h
      if blockDepth > 0 then
        if c == '\n' then
          line := line + 1
          pos := nextPos
        else if c == '/' then
          if h2 : nextPos.atEnd input then
            pos := nextPos
          else if nextPos.get' input h2 == '-' then
            blockDepth := blockDepth + 1
            pos := nextPos.next' input h2
          else
            pos := nextPos
        else if c == '-' then
          if h2 : nextPos.atEnd input then
            pos := nextPos
          else if nextPos.get' input h2 == '/' then
            blockDepth := blockDepth - 1
            pos := nextPos.next' input h2
          else
            pos := nextPos
        else
          pos := nextPos
      else
        -- Normal code mode
        if c == '\n' then
          line := line + 1
          pos := nextPos
        else if c == '-' then
          if h2 : nextPos.atEnd input then
            pos := nextPos
          else if nextPos.get' input h2 == '-' then
            -- Line comment: skip to newline or EOF
            let mut p := nextPos.next' input h2
            for _ in [:maxSteps] do
              if hp : p.atEnd input then
                break
              else
                let ch := p.get' input hp
                if ch == '\n' then
                  break
                else
                  p := p.next' input hp
            pos := p
          else
            pos := nextPos
        else if c == '/' then
          if h2 : nextPos.atEnd input then
            pos := nextPos
          else if nextPos.get' input h2 == '-' then
            blockDepth := 1
            pos := nextPos.next' input h2
          else
            pos := nextPos
        else if c == '"' then
          -- String literal: skip until unescaped closing quote
          let mut p := nextPos
          for _ in [:maxSteps] do
            if hp : p.atEnd input then
              break
            else
              let ch := p.get' input hp
              let p' := p.next' input hp
              if ch == '\\' then
                if hp2 : p'.atEnd input then
                  p := p'
                  break
                else
                  if p'.get' input hp2 == '\n' then
                    line := line + 1
                  p := p'.next' input hp2
              else if ch == '"' then
                p := p'
                break
              else
                if ch == '\n' then
                  line := line + 1
                p := p'
          pos := p
        else if c == '\'' then
          -- Char literal (e.g. '"', '\n', '\''): skip if well-formed
          if h2 : nextPos.atEnd input then
            pos := nextPos
          else
            let c1 := nextPos.get' input h2
            let p2 := nextPos.next' input h2
            if c1 == '\\' then
              -- Escape sequence inside char literal: consume the escaped char first (e.g. '\'' or '\\'),
              -- then scan up to 6 remaining chars (for \xNN / \uNNNN) for the closing '\''.
              if h2e : p2.atEnd input then
                pos := nextPos
              else if p2.get' input h2e == '\n' then
                pos := nextPos
              else
                let mut p := p2.next' input h2e
                let mut closed := false
                for _ in [:7] do
                  if hp : p.atEnd input then
                    break
                  else
                    let ch := p.get' input hp
                    let p' := p.next' input hp
                    if ch == '\n' then
                      break
                    else if ch == '\'' then
                      p := p'
                      closed := true
                      break
                    else
                      p := p'
                pos := if closed then p else nextPos
            else if c1 != '\'' && c1 != '\n' then
              if h3 : p2.atEnd input then
                pos := nextPos
              else if p2.get' input h3 == '\'' then
                pos := p2.next' input h3
              else
                pos := nextPos
            else
              pos := nextPos
        else if Lean.isIdFirst c then
          -- Identifier token
          let startPos := pos
          let mut p := nextPos
          for _ in [:maxSteps] do
            if hp : p.atEnd input then
              break
            else if Lean.isIdRest (p.get' input hp) then
              p := p.next' input hp
            else
              break
          let tok := String.Pos.Raw.extract input startPos p
          if isBannedToken tok then
            hits := hits.push { file, line, token := tok }
          pos := p
        else
          pos := nextPos
  return hits

/-! ### Shared-Cache Iterative Kernel Axiom Collector (Zero `partial`) -/

/-- Insert all elements of `src` into `dst` without duplicates. -/
def mergeAxioms (dst src : Array Name) : Array Name :=
  src.foldl (init := dst) fun acc ax =>
    if acc.contains ax then acc else acc.push ax

/-- Direct constant dependencies and optional self-axiom of a `ConstantInfo`. -/
def constantDirectDeps (c : Name) (cinfo : ConstantInfo) : Option Name × Array Name :=
  match cinfo with
  | .axiomInfo v  => (some c, v.type.getUsedConstants)
  | .defnInfo v   => (none, v.type.getUsedConstants ++ v.value.getUsedConstants)
  | .thmInfo v    => (none, v.type.getUsedConstants ++ v.value.getUsedConstants)
  | .opaqueInfo v => (none, v.type.getUsedConstants ++ v.value.getUsedConstants)
  | .quotInfo _   => (none, #[])
  | .ctorInfo v   => (none, v.type.getUsedConstants)
  | .recInfo v    => (none, v.type.getUsedConstants)
  | .inductInfo v => (none, v.type.getUsedConstants ++ v.ctors.toArray)

structure CollectorState where
  cache : Std.HashMap Name (Array Name) := {}

structure ActiveFrame where
  name : Name
  depth : Nat
  low : Nat
  deps : Array Name
  nextIdx : Nat
  axioms : Array Name
  deriving Inhabited

/-- Iteratively collect all axioms transitively referenced by `root` in the kernel environment
(with private bodies exposed via `env.setExporting false`), caching finalized results across calls. -/
def collectAxiomsCached (env : Environment) (st : CollectorState) (root : Name) :
    IO (Array Name × CollectorState) := do
  if let some cached := st.cache[root]? then
    return (cached, st)
  let consts := env.checked.get.constants
  let mut cache := st.cache
  let mut inProgress : Std.HashMap Name Nat := {}
  let mut stack : Array ActiveFrame := #[]
  let mut rootResult : Array Name := #[]

  let pushNode (c : Name) (depth : Nat)
      (inProg : Std.HashMap Name Nat) (stk : Array ActiveFrame) :
      Std.HashMap Name Nat × Array ActiveFrame :=
    match consts.find? c with
    | none => (inProg, stk)
    | some cinfo =>
      let (selfAx, deps) := constantDirectDeps c cinfo
      let initAxs := match selfAx with | some ax => #[ax] | none => #[]
      let frame : ActiveFrame := {
        name := c, depth := depth, low := depth,
        deps := deps, nextIdx := 0, axioms := initAxs
      }
      (inProg.insert c depth, stk.push frame)

  let (inProg0, stk0) := pushNode root 0 inProgress stack
  inProgress := inProg0
  stack := stk0

  -- Bounded by a generous step cap (kernel constant graph has < 10^6 edges total).
  let maxSteps : Nat := 100000000
  for _ in [:maxSteps] do
    if stack.isEmpty then
      break
    else
      let topIdx := stack.size - 1
      let frame := stack[topIdx]!
      if frame.nextIdx < frame.deps.size then
        let dep := frame.deps[frame.nextIdx]!
        let frame' := { frame with nextIdx := frame.nextIdx + 1 }
        if let some depAxs := cache[dep]? then
          stack := stack.set! topIdx { frame' with axioms := mergeAxioms frame'.axioms depAxs }
        else if let some backDepth := inProgress[dep]? then
          let newLow := Nat.min frame'.low backDepth
          stack := stack.set! topIdx { frame' with low := newLow }
        else
          stack := stack.set! topIdx frame'
          let (inProg', stk') := pushNode dep stack.size inProgress stack
          inProgress := inProg'
          stack := stk'
      else
        -- Finished all dependencies of `frame`
        stack := stack.pop
        inProgress := inProgress.erase frame.name
        let sortedAxs := frame.axioms.qsort Name.lt
        -- Only cache if this node did not depend on an unfinished ancestor in a cycle
        if frame.low >= frame.depth then
          cache := cache.insert frame.name sortedAxs
        if stack.isEmpty then
          rootResult := sortedAxs
          break
        else
          let parentIdx := stack.size - 1
          let parent := stack[parentIdx]!
          let parent' := {
            parent with
            axioms := mergeAxioms parent.axioms sortedAxs
            low := Nat.min parent.low frame.low
          }
          stack := stack.set! parentIdx parent'

  if !stack.isEmpty then
    throw <| IO.userError s!"axiom collector exceeded step limit while auditing {root}"
  return (rootResult, { cache })

/-- Recognize Lean's compiler-generated `*.ctorIdx._impl` helper for inductive types,
verifying that the prefix actually names an `.inductInfo` in the environment. -/
def isCompilerCtorIdxImpl (env : Environment) (cName : Name) : Bool :=
  match cName with
  | .str (.str indName "ctorIdx") "_impl" =>
    match env.find? indName with
    | some (.inductInfo _) => true
    | _ => false
  | _ => false

/-- Recognize Lean's compiler-generated `*._unsafe_rec` runtime codegen mirror emitted
for ordinary total recursive definitions. -/
def isCompilerUnsafeRec (cName : Name) : Bool :=
  match cName with
  | .str _ "_unsafe_rec" => true
  | _ => false

/-- Check whether a declaration violates kernel safety hygiene (user `unsafe`, `partial`, or `opaque`). -/
def extraHygieneViolations (env : Environment) (cName : Name) (cinfo : ConstantInfo) : Array Name := Id.run do
  let mut flags : Array Name := #[]
  if cinfo.isUnsafe && !isCompilerCtorIdxImpl env cName then
    flags := flags.push `«unsafe»
  if cinfo.isPartial && !isCompilerUnsafeRec cName then
    flags := flags.push `«partial»
  if cinfo matches .opaqueInfo _ then
    flags := flags.push `«opaque»
  return flags

structure BadDecl where
  modName : Name
  declName : Name
  badAxioms : Array Name

structure CliConfig where
  skipScan : Bool := false
  showHelp : Bool := false
  explicitMods : Array Name := #[]

def parseArgs (args : List String) : Except String CliConfig := do
  let mut cfg : CliConfig := {}
  for arg in args do
    if arg == "--fast" || arg == "--skip-scan" then
      cfg := { cfg with skipScan := true }
    else if arg == "-h" || arg == "--help" then
      cfg := { cfg with showHelp := true }
    else if arg.startsWith "-" then
      throw s!"unknown option: {arg}"
    else
      let modName := parseModuleName arg
      if modName.isAnonymous then
        throw s!"invalid module name: {arg}"
      cfg := { cfg with explicitMods := cfg.explicitMods.push modName }
  return cfg

def printUsage : IO Unit := do
  IO.println "Usage: lake exe axioms [OPTIONS] [ModuleName ...]"
  IO.println ""
  IO.println "Audit all RhoFloor modules (or specified modules) using Lean.importModules"
  IO.println "with importAll := true (public + private declarations) and source banned-token scan."
  IO.println ""
  IO.println "Options:"
  IO.println "  --fast, --skip-scan   Skip source banned-token scan"
  IO.println "  -h, --help            Print this help message"

def runAudit (args : List String) : IO UInt32 := do
  let cfg ← match parseArgs args with
    | .ok c => pure c
    | .error err =>
      IO.eprintln s!"ERROR: {err}"
      printUsage
      return 1

  if cfg.showHelp then
    printUsage
    return 0

  let targets : Array (Name × System.FilePath) ←
    if cfg.explicitMods.isEmpty then
      discoverRhoFloorModules
    else
      pure (cfg.explicitMods.map fun m => (m, moduleNameToPath m))

  if targets.isEmpty then
    IO.eprintln "ERROR: no RhoFloor modules found to audit."
    return 1

  -- Step 1: Source banned-token scan (unless --fast / --skip-scan)
  let mut allTokenHits : Array TokenHit := #[]
  if !cfg.skipScan then
    for (_, path) in targets do
      if !(← path.pathExists) then
        IO.eprintln s!"ERROR: source file not found for banned-token scan: {path}"
        return 1
      let content ← IO.FS.readFile path
      let hits := scanSourceForBannedTokens path content
      allTokenHits := allTokenHits ++ hits

  -- Step 2: Verify compiled `.olean` files exist, then load all target modules with
  -- `importAll := true` and `OLeanLevel.private` so both public and private bodies are loaded.
  Lean.initSearchPath (← Lean.findSysroot)
  let mut missingOleans : Array Name := #[]
  for (modName, _) in targets do
    let oleanPath? ← try
      let p ← Lean.findOLean modName
      pure (if ← p.pathExists then some p else none)
    catch _ =>
      pure none
    if oleanPath?.isNone then
      missingOleans := missingOleans.push modName
  if !missingOleans.isEmpty then
    for m in missingOleans do
      IO.eprintln s!"ERROR: missing compiled .olean for module {m} (run 'lake build' first)."
    return 1

  let imports : Array Import := targets.map fun (modName, _) =>
    { module := modName, importAll := true }
  let env ← Lean.importModules imports {} (trustLevel := 0) (loadExts := false) (level := .private)
  let privateEnv := env.setExporting false

  -- Step 3: Audit EVERY declaration (public and private) in every target module
  let mut st : CollectorState := {}
  let mut totalDecls : Nat := 0
  let mut totalBad : Nat := 0
  let mut allBadDecls : Array BadDecl := #[]

  for (modName, _) in targets do
    let some modIdx := privateEnv.getModuleIdx? modName
      | do
        IO.eprintln s!"ERROR: module {modName} not found in imported environment."
        return 1
    let modData := privateEnv.header.moduleData[modIdx]!
    let mut modDecls : Nat := 0
    let mut modBad : Nat := 0
    for cName in modData.constNames, cInfo in modData.constants do
      modDecls := modDecls + 1
      let (axs, st') ← collectAxiomsCached privateEnv st cName
      st := st'
      let disallowed := (axs.filter fun ax => !isAllowedAxiom ax) ++ extraHygieneViolations privateEnv cName cInfo
      if !disallowed.isEmpty then
        modBad := modBad + 1
        allBadDecls := allBadDecls.push { modName, declName := cName, badAxioms := disallowed }
    totalDecls := totalDecls + modDecls
    totalBad := totalBad + modBad
    IO.println s!"{modName}: {modDecls} decls checked, bad={modBad}"

  -- Step 4: Report failures (if any) and summary
  for bad in allBadDecls do
    let axList := String.intercalate ", " (bad.badAxioms.toList.map toString)
    IO.eprintln s!"FAIL [axiom] {bad.modName} :: {bad.declName} -> [{axList}]"

  for hit in allTokenHits do
    IO.eprintln s!"FAIL [token] {hit.file}:{hit.line}: banned token '{hit.token}'"

  let scanLabel := if cfg.skipScan then "skipped" else toString allTokenHits.size
  IO.println s!"TOTAL: {targets.size} modules, {totalDecls} declarations checked, bad={totalBad}, banned_token_hits={scanLabel}"

  if totalBad > 0 || allTokenHits.size > 0 then
    IO.eprintln s!"FAIL: found {totalBad} bad declaration(s) and {allTokenHits.size} banned token hit(s)."
    return 1
  else
    IO.println "PASS: all declarations use only [propext, Classical.choice, Quot.sound]"
    return 0

end RhoFloorAudit

def main (args : List String) : IO UInt32 :=
  RhoFloorAudit.runAudit args
