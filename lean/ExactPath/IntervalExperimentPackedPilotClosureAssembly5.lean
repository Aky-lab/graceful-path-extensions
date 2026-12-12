import ExactPath.IntervalExperimentPackedPilotClosure5_00000
import ExactPath.IntervalExperimentKernelSharding

namespace ExactPath.IntervalExperiment.Kernel.IntervalExperimentPackedPilot
noncomputable section
set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option Elab.async false

theorem closed5 : closureCheck catalogue 5=true := by
  apply closure_of_rectangles
  intro size hp hl
  have h : size=1 ∨ size=2 ∨ size=3 ∨ size=4 := by omega
  rcases h with rfl | rfl | rfl | rfl
  · exact rect5_1_000000
  · exact rect5_2_000001
  · exact rect5_3_000002
  · exact rect5_4_000003

end
end ExactPath.IntervalExperiment.Kernel.IntervalExperimentPackedPilot
