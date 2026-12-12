import ExactPath.IntervalExperimentPackedPilotClosure6_00000
import ExactPath.IntervalExperimentKernelSharding

namespace ExactPath.IntervalExperiment.Kernel.IntervalExperimentPackedPilot
noncomputable section
set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option Elab.async false

theorem closed6 : closureCheck catalogue 6=true := by
  apply closure_of_rectangles
  intro size hp hl
  have h : size=1 ∨ size=2 ∨ size=3 ∨ size=4 ∨ size=5 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl
  · exact rect6_1_000000
  · exact rect6_2_000001
  · exact rect6_3_000002
  · exact rect6_4_000003
  · exact rect6_5_000004

end
end ExactPath.IntervalExperiment.Kernel.IntervalExperimentPackedPilot
