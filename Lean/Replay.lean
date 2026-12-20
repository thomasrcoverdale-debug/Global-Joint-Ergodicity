import Lean.Replay

/-! Replay the project constants against the external imports only.
Reject a missing module, an unexpected declaration kind, any skipped
theorem, or a pre-existing name. -/
open Lean

def isLocalModule (n : Name) := (`Mixed).isPrefixOf n || (`Dynamics).isPrefixOf n

def main : IO Unit := do
  initSearchPath (← findSysroot)
  -- Read the module files once, then build a separate base environment
  -- solely from the external part of the import closure. Loading the
  -- external object files twice can create a large relocated copy.
  let (_, files) ← withImporting do (importModulesCore #[{module := `Dynamics}, {module := `Mixed}]).run
  let mut deps : ImportState := {}
  for i in [:files.moduleNames.size] do
    let n := files.moduleNames[i]!
    unless isLocalModule n do
      for imp in files.moduleData[i]!.imports do
        if isLocalModule imp.module then
          throw <| IO.userError s!"External dependency on project: {n}"
        if !imp.runtimeOnly && !deps.moduleNameSet.contains imp.module then
          throw <| IO.userError s!"Missing external dependency: {imp.module}"
      let some region := files.regions[i]? | throw <| IO.userError s!"Missing region: {n}"
      deps := { deps with
        moduleNames := deps.moduleNames.push n
        moduleNameSet := deps.moduleNameSet.insert n
        moduleData := deps.moduleData.push files.moduleData[i]!
        regions := deps.regions.push region }
  IO.println s!"Read {files.moduleNames.size} modules, {deps.moduleNames.size} external."
  (← IO.getStdout).flush
  let mut src : Std.HashMap Name ConstantInfo := {}
  let mut external : NameSet := {}
  let mut mods := 0
  let mut proofs := 0
  let mut skipped := 0
  for i in [:files.moduleNames.size] do
    let n := files.moduleNames[i]!
    if isLocalModule n then
      if n != `Dynamics && n != `Mixed then mods := mods + 1
      let data := files.moduleData[i]!
      for imp in data.imports do
        unless isLocalModule imp.module do
          external := external.insert imp.module
      for ci in data.constants do
        if ci.isUnsafe || ci.isPartial then
          if let .thmInfo _ := ci then throw <| IO.userError s!"Skipped theorem {ci.name}"
          skipped := skipped + 1
          continue
        if let .axiomInfo _ := ci then throw <| IO.userError s!"Unexpected postulate {ci.name}"
        if let .thmInfo _ := ci then proofs := proofs + 1
        src := src.insert ci.name ci
  if mods == 0 || proofs == 0 then throw <| IO.userError "No project proofs"
  IO.println s!"Excluded {skipped} non-theorem declarations marked unsafe or partial by Lean."
  let imports := external.toList.toArray.map (fun n => ({ module := n } : Import))
  let base ← withImporting do finalizeImport deps imports {} 0 false false
  if base.header.moduleNames.any (isLocalModule ·) then
    throw <| IO.userError "Project module in base"
  for (n, _) in src.toList do
    if base.toKernelEnv.constants.contains n then throw <| IO.userError s!"Already present in base environment {n}"
  IO.println s!"Replaying {src.size} distinct constants from {mods} modules."
  let mut checked := base
  for i in [:files.moduleNames.size] do
    let n := files.moduleNames[i]!
    if isLocalModule n then
      let mut block : Std.HashMap Name ConstantInfo := {}
      for ci in files.moduleData[i]!.constants do
        if !ci.isUnsafe && !ci.isPartial then
          if let some prev := checked.toKernelEnv.find? ci.name then
            unless prev.type == ci.type && prev.value? == ci.value? && prev.levelParams == ci.levelParams do throw <| IO.userError s!"Inconsistent duplicate {ci.name}"
          else
            block := block.insert ci.name ci
      -- Keep the kernel's checked declarations across module boundaries.
      -- A fresh elaboration index keeps private names scoped by module.
      let next ← Environment.replay block checked
      checked := Environment.ofKernelEnv next.toKernelEnv
      if n != `Dynamics && n != `Mixed then IO.println s!"Replayed {n} ({block.size})"
      (← IO.getStdout).flush
  for (n, _) in src.toList do
    unless checked.toKernelEnv.constants.contains n do throw <| IO.userError s!"Missing after replay {n}"
  IO.println s!"PASS. Kernel replay accepted {src.size} distinct project constants."
