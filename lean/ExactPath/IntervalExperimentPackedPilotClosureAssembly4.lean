import ExactPath.IntervalExperimentPackedPilotClosure4_00000
import ExactPath.IntervalExperimentKernelSharding

namespace ExactPath.IntervalExperiment.Kernel.IntervalExperimentPackedPilot
noncomputable section
set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option Elab.async false

theorem closed4 : closureCheck catalogue 4=true := by
  apply closure_of_rectangles
  intro size hp hl
  have h : size=1 ∨ size=2 ∨ size=3 := by omega
  rcases h with rfl | rfl | rfl
  · exact rect4_1_000000
  · exact rect4_2_000001
  · exact rect4_3_000002

end
end ExactPath.IntervalExperiment.Kernel.IntervalExperimentPackedPilot
