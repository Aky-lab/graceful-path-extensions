import ExactPath.LeafInsertionHistoryEquivalence
import Lean.Util.CollectAxioms
import Lean.Elab.Command

open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let allowed := #[`propext, `Classical.choice, `Quot.sound]
  let mut count := 0
  for (name, _) in env.constants.toList do
    if (`ExactPath.LeafInsertion).isPrefixOf name then
      count := count + 1
      for axiomName in ← Lean.collectAxioms name do
        unless allowed.contains axiomName do
          throwError "{name} depends on forbidden axiom {axiomName}"
  logInfo m!"Axiom audit passed for {count} reconstructed leaf-insertion declarations."
