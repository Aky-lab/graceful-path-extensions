import ExactPath.IntervalExperimentPackedPilotData
import ExactPath.IntervalExperimentKernelRectangles

namespace ExactPath.IntervalExperiment.Kernel.IntervalExperimentPackedPilot
noncomputable section
set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option Elab.async false

theorem rect3_1_000000 : closureRect catalogue 3 1 ((catalogue 2).subtree []) ((catalogue 1).subtree [])=true := by decide +kernel
theorem rect3_2_000001 : closureRect catalogue 3 2 ((catalogue 1).subtree []) ((catalogue 2).subtree [])=true := by decide +kernel

end
end ExactPath.IntervalExperiment.Kernel.IntervalExperimentPackedPilot
