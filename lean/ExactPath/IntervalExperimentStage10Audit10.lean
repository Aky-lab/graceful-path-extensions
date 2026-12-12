import ExactPath.IntervalExperimentStage10Endpoint10
import Lean.Util.CollectAxioms

/-! Audit the actual finite cardinality endpoints. This command supplies no
mathematical premise: each theorem has already been checked by Lean's kernel. -/
open Lean Elab Command
run_cmd do
  for name in [``ExactPath.IntervalExperiment.Kernel.Stage10.exact_orders_10,
      ``ExactPath.IntervalExperiment.Kernel.Stage10.literal_orders_length_10,
      ``ExactPath.IntervalExperiment.Kernel.Stage10.soundThrough10,
      ``ExactPath.IntervalExperiment.Kernel.Stage10.completeThrough10] do
    let axioms ← Lean.collectAxioms name
    for axiomName in axioms do
      unless axiomName == ``propext || axiomName == ``Classical.choice || axiomName == ``Quot.sound do
        throwError "Unexpected axiom {axiomName} in {name}"
  logInfo "The actual order-10 endpoints and reusable prefix use only the standard three axioms."

#print axioms ExactPath.IntervalExperiment.Kernel.Stage10.exact_orders_10
#print axioms ExactPath.IntervalExperiment.Kernel.Stage10.literal_orders_length_10
