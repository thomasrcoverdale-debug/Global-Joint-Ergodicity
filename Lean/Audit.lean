import Dynamics
import Mixed
import Lean

/-!
Check the transitive axiom dependencies of every theorem in every imported
project module. This includes private lemmas and generated proofs. Use
a shared visited set, as in Lean.collectAxioms, to traverse the graph once.
-/
open Lean
set_option maxHeartbeats 0 in
run_cmd do
  let env ← getEnv
  let mut roots : Array Name := #[]
  let mut modules := 0
  let mut added := 0
  for idx in [:env.header.moduleNames.size] do
    let mod := env.header.moduleNames[idx]!
    if (`Dynamics).isPrefixOf mod || (`Mixed).isPrefixOf mod then
      let data := env.header.moduleData[idx]!
      if mod != `Dynamics && mod != `Mixed then
        modules := modules + 1
        IO.println s!"Auditing {mod}"
      for c in data.constants do
        if let .thmInfo _ := c then
          roots := roots.push c.name
          if (`Mixed).isPrefixOf mod then added := added + 1
          if (`Mixed).isPrefixOf mod && !c.name.isInternal && !isPrivateName c.name then
            IO.println s!"DECL|{mod}|{c.name}"
  if modules == 0 || roots.isEmpty then throwError "No proof modules found"
  let visit : CollectAxioms.M Unit := do
    for n in roots do CollectAxioms.collect n
  let (_, result) := (visit.run env).run {}
  for a in result.axioms do
    unless #[`propext, `Classical.choice, `Quot.sound].contains a do
      throwError "Unexpected axiom dependency {a}"
  IO.println s!"New theorem entries in Mixed modules: {added}."
  IO.println s!"PASS. Theorem declarations checked: {roots.size}. Modules checked: {modules}. Axioms: {result.axioms}"

#print axioms Mixed.mixed_averages
#print axioms Mixed.conjecture_1_7
#print axioms Mixed.fmk_two_maps
#print axioms Mixed.of_real_shifts
#print axioms Mixed.conjecture_1_7_of_real
#print axioms Mixed.condExp_aeInvariants
#print axioms Mixed.indicators
