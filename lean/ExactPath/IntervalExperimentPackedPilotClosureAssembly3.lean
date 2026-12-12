import ExactPath.IntervalExperimentPackedPilotClosure3_00000
import ExactPath.IntervalExperimentKernelSharding

namespace ExactPath.IntervalExperiment.Kernel.IntervalExperimentPackedPilot
noncomputable section
set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option Elab.async false

theorem closed3 : closureCheck catalogue 3=true := by
  apply closure_of_rectangles
  intro size hp hl
  have h : size=1 ∨ size=2 := by omega
  rcases h with rfl | rfl
  · exact rect3_1_000000
  · exact rect3_2_000001

end
end ExactPath.IntervalExperiment.Kernel.IntervalExperimentPackedPilot
