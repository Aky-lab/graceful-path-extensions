import ExactPathAll
import Lean.Util.CollectAxioms

/-! Reject nonstandard axioms in every declaration in the project namespace.
In particular, a proof containing `sorry` makes this command fail. -/
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let allowed := #[`propext, `Classical.choice, `Quot.sound]
  let mut count := 0
  for (name, _) in env.constants.toList do
    if (`ExactPath).isPrefixOf name then
      count := count + 1
      for axiomName in ← Lean.collectAxioms name do
        unless allowed.contains axiomName do
          throwError "{name} depends on forbidden axiom {axiomName}"
  logInfo m!"Axiom audit passed for {count} ExactPath declarations."

