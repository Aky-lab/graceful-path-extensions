import ExactPath.IntervalExperimentPackedPilotWitnessAssembly2
import ExactPath.IntervalExperimentPackedPilotWitnessAssembly3
import ExactPath.IntervalExperimentPackedPilotWitnessAssembly4
import ExactPath.IntervalExperimentPackedPilotWitnessAssembly5
import ExactPath.IntervalExperimentPackedPilotWitnessAssembly6
import ExactPath.IntervalExperimentPackedPilotWitnessAssembly7
import ExactPath.IntervalExperimentPackedPilotWitnessAssembly8
import ExactPath.IntervalExperimentPackedPilotWitnessAssembly9
import ExactPath.IntervalExperimentPackedPilotClosureAssembly2
import ExactPath.IntervalExperimentPackedPilotClosureAssembly3
import ExactPath.IntervalExperimentPackedPilotClosureAssembly4
import ExactPath.IntervalExperimentPackedPilotClosureAssembly5
import ExactPath.IntervalExperimentPackedPilotClosureAssembly6
import ExactPath.IntervalExperimentPackedPilotClosureAssembly7
import ExactPath.IntervalExperimentPackedPilotClosureAssembly8
import ExactPath.IntervalExperimentPackedPilotClosureAssembly9
import ExactPath.IntervalExperimentKernelCardinality

namespace ExactPath.IntervalExperiment.Kernel.IntervalExperimentPackedPilot
noncomputable section
set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option Elab.async false

theorem all_witnesses (j : Nat) (hj : 2≤j) (hK : j≤9) : (families j).checkAll catalogue j=true := by
  have h : j=2 ∨ j=3 ∨ j=4 ∨ j=5 ∨ j=6 ∨ j=7 ∨ j=8 ∨ j=9 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact witnesses2
  · exact witnesses3
  · exact witnesses4
  · exact witnesses5
  · exact witnesses6
  · exact witnesses7
  · exact witnesses8
  · exact witnesses9
theorem all_closed (j : Nat) (hj : 2≤j) (hK : j≤9) : closureCheck catalogue j=true := by
  have h : j=2 ∨ j=3 ∨ j=4 ∨ j=5 ∨ j=6 ∨ j=7 ∨ j=8 ∨ j=9 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact closed2
  · exact closed3
  · exact closed4
  · exact closed5
  · exact closed6
  · exact closed7
  · exact closed8
  · exact closed9
theorem exact_orders_9 : Nat.card {es : ExactPath.IntervalExperiment.Order // ExactPath.IntervalExperiment.Reachable 9 es}=810 := by
  have h := reachable_card_of_kernel_checks catalogue families 9 9 0 7801098020343241857
    (by decide) (by decide) rfl rfl (by intro j hj hK; cases j with | zero => omega | succ j => cases j with | zero => omega | succ j => rfl)
    all_witnesses all_closed ordered9
  exact h.trans size9
#print axioms exact_orders_9

end
end ExactPath.IntervalExperiment.Kernel.IntervalExperimentPackedPilot
