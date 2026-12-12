import Lean.Replay
import Lean.Util.Path

/-! Recheck the project in a fresh kernel environment. Only external library
modules are imported. Local constants are read from the freshly built artifacts
and submitted to Lean.Environment.replay. -/
open Lean

def main (args : List String) : IO Unit := do
  initSearchPath (← findSysroot)
  let mut localNames : NameSet := {}
  for s in args do
    localNames := localNames.insert s.toName
  if !localNames.contains `Window then throw <| IO.userError "Missing root module"
  let mut decls : Std.HashMap Name ConstantInfo := {}
  let mut libs : Array Import := #[]
  let mut nThms := 0
  for s in args do
    let name := s.toName
    let file ← findOLean name
    let (data, _) ← readModuleData file
    for dep in data.imports do
      if !localNames.contains dep.module then
        if Name.isPrefixOf `Window dep.module then throw <| IO.userError "Missing local module"
        libs := libs.push dep
    for ci in data.constants do
      if ci.isUnsafe && ci.name.isInternal then continue
      if ci.isUnsafe || ci.isPartial then throw <| IO.userError s!"Unsupported declaration: {ci.name}"
      if let .axiomInfo _ := ci then throw <| IO.userError s!"Local axiom: {ci.name}"
      if let some old := decls[ci.name]? then
        if old.type != ci.type then throw <| IO.userError s!"Inconsistent declaration: {ci.name}"
      else
        if let .thmInfo _ := ci then nThms := nThms + 1
      decls := decls.insert ci.name ci
  if nThms == 0 then throw <| IO.userError "No theorem declarations"
  let base ← importModules libs {}
  for n in base.header.moduleNames do
    if Name.isPrefixOf `Window n then throw <| IO.userError "Unexpected preloaded project module"
  let checked ← base.replay decls
  for (n, _) in decls do
    if !checked.contains n then throw <| IO.userError s!"Absent after kernel replay: {n}"
  IO.println s!"PASS Lean.Environment.replay: {args.length} modules, {decls.size} distinct logical declarations ({nThms} theorem declarations including internal helpers)."
