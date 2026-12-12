import ExactPath.IntervalExperimentPackedPilotData
import ExactPath.IntervalExperimentKernelRectangles

namespace ExactPath.IntervalExperiment.Kernel.IntervalExperimentPackedPilot
noncomputable section
set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option Elab.async false

theorem rect4_1_000000 : closureRect catalogue 4 1 ((catalogue 3).subtree []) ((catalogue 1).subtree [])=true := by decide +kernel
theorem rect4_2_000001 : closureRect catalogue 4 2 ((catalogue 2).subtree []) ((catalogue 2).subtree [])=true := by decide +kernel
theorem rect4_3_000002 : closureRect catalogue 4 3 ((catalogue 1).subtree []) ((catalogue 3).subtree [])=true := by decide +kernel

end
end ExactPath.IntervalExperiment.Kernel.IntervalExperimentPackedPilot
