import ExactPath.IntervalExperimentFastCardinality
import ExactPath.IntervalExperimentFastPrefixCounts
import ExactPath.IntervalExperimentFastAssembly
import Lean.Util.CollectAxioms

/-! Audit the mathematical bridge and its unchanged literal prefix. This
command checks axiom dependencies; it supplies no mathematical premise. -/
open Lean Elab Command
run_cmd do
  let env ← getEnv
  let mut checked := 0
  for (name,_) in env.constants.toList do
    if (`ExactPath.IntervalExperiment).isPrefixOf name then
      let axioms ← Lean.collectAxioms name
      for axiomName in axioms do
        unless axiomName == ``propext || axiomName == ``Classical.choice || axiomName == ``Quot.sound do
          throwError "Unexpected axiom {axiomName} in {name}"
      checked := checked+1
  logInfo m!"Checked {checked} interval-experiment declarations; only the standard three axioms occur."

#print axioms ExactPath.IntervalExperiment.Kernel.fastWitnessCheck_sound
#print axioms ExactPath.IntervalExperiment.Kernel.shiftedJoinKey_correct
#print axioms ExactPath.IntervalExperiment.Kernel.shiftClosure_complete
#print axioms ExactPath.IntervalExperiment.Kernel.reachable_card_of_fast_extension
