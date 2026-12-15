import Lean

open Lean Meta

private def permitted : Array Name := #[`propext,`Classical.choice,`Quot.sound]

private def checkDependencies (env : Environment) (roots : Array Name) : IO Unit := do
  let mut pending := roots
  let mut seen : Std.HashSet Name := {}
  let mut found : Std.HashSet Name := {}
  let all := env.checked.get.constants
  while let some n := pending.back? do
    pending := pending.pop
    if seen.contains n then continue
    seen := seen.insert n
    let some c := all.find? n | throw (IO.userError s!"Missing constant {n}")
    match c with
    | .defnInfo _ | .thmInfo _ | .opaqueInfo _ | .inductInfo _ | .ctorInfo _
    | .recInfo _ | .quotInfo _ => pure ()
    | _ =>
      unless permitted.contains n do throw (IO.userError s!"Unexpected assumption {n}")
      found := found.insert n
    for k in c.getUsedConstantsAsSet do
      if !seen.contains k then pending := pending.push k
  unless found.size == permitted.size do throw (IO.userError "Unexpected assumption set")
  IO.println s!"PASS roots={roots.size} closure={seen.size} assumptions={permitted.filter found.contains}"

private def helper (n : Name) : Bool :=
  match n with
  | .str _ s => s.startsWith "eq_" || s.startsWith "_proof_" || s.startsWith "_simp_" ||
    ["congr_simp","sizeOf_spec","ofNat_ctorIdx","injEq","inj","noConfusion","casesOn","below",
     "ibelow","brecOn","recOn"].contains s
  | _ => false

private def checkBody (source : Std.HashSet Name) : MetaM Unit := do
  let .thmInfo cap ← getConstInfo `RhoFloor.Track81.track81_master_capstone
    | throwError "Capstone missing"
  let mut todo := source
  let mut ty := cap.type
  let mut pf := cap.value
  for i in [:source.size] do
    let mut goal := ty
    let mut term := pf
    if i+1 < source.size then
      unless ty.isAppOfArity ``And 2 && pf.isAppOfArity ``And.intro 4 do
        throwError "Expected literal conjunction at {i}"
      goal := ty.appFn!.appArg!
      term := pf.appFn!.appArg!
      ty := ty.appArg!
      pf := pf.appArg!
    let .const n _ := term | throwError "Nonconstant proof at {i}"
    unless todo.contains n do throwError "Surplus or repeated proof at {i}, {n}"
    let .thmInfo _ ← getConstInfo n | throwError "Expected theorem {n}"
    unless ← isDefEq goal (← inferType term) do throwError "Type mismatch at {n}"
    todo := todo.erase n
  unless todo.isEmpty do throwError "Incomplete coverage {todo.toArray}"
  IO.println s!"PASS exact set, isDefEq and direct proof constants {source.size}/{source.size}"

private def audit (modules : Array Name) : MetaM Unit := do
  let env := (← getEnv).setExporting false
  let mut roots := #[]
  let mut source : Std.HashSet Name := {}
  let mut generated := 0
  let mut priv := 0
  let mut caps := #[]
  IO.println "module public private publicThm privateThm"
  for m in modules do
    let some idx := env.getModuleIdx? m | throwError "Missing module {m}"
    let data := env.header.moduleData[idx]!
    unless data.constants.size == data.constNames.size && !data.constNames.isEmpty do
      throwError "Incomplete module {m}"
    let mut npriv := 0
    let mut nth := 0
    let mut hidden := 0
    for c in data.constants do
      let n := c.name
      roots := roots.push n
      if isPrivateName n then npriv := npriv+1
      if let .thmInfo _ := c then
        if isPrivateName n then
          hidden := hidden+1
        else
          nth := nth+1
          if (env.getProjectionFnInfo? n).isSome then
            generated := generated+1
          else if (Lean.declRangeExt.find? env n).isSome then
            if m == `RhoFloor.Frontier.Track81 then caps := caps.push n
            else
              source := source.insert n
          else
            unless helper n do throwError"Unclassified range-less theorem {n}"
            generated := generated+1
    priv := priv+npriv
    IO.println s!"{m} {data.constants.size-npriv} {npriv} {nth} {hidden}"
  unless caps == #[`RhoFloor.Track81.track81_master_capstone] do
    throwError "Unexpected umbrella declarations {caps}"
  IO.println s!"PASS modules={modules.size} public={roots.size-priv} private={priv} components={source.size} generated={generated} capstones=1"
  checkDependencies env roots
  checkBody source

def main : IO Unit := do
  Lean.initSearchPath (← Lean.findSysroot)
  let mut modules := #[]
  for f in ← System.FilePath.readDir "RhoFloor/Frontier" do
    if f.fileName.startsWith "Track81" && f.fileName.endsWith ".lean" then
      modules := modules.push (Name.str `RhoFloor.Frontier (f.fileName.dropEnd 5).toString)
  modules := modules.qsort (fun a b => a.toString < b.toString)
  let imports := modules.map fun n => ({module := n, importAll := true} : Import)
  let env ← Lean.importModules imports {} (level := .private) (trustLevel := 0)
  let _ ← (audit modules).toIO {fileName := "Audit.lean",fileMap := default} {env}
