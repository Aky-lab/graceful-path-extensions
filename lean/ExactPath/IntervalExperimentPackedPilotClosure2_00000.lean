import ExactPath.IntervalExperimentPackedPilotData
import ExactPath.IntervalExperimentKernelRectangles

namespace ExactPath.IntervalExperiment.Kernel.IntervalExperimentPackedPilot
noncomputable section
set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option Elab.async false

theorem rect2_1_000000 : closureRect catalogue 2 1 ((catalogue 1).subtree []) ((catalogue 1).subtree [])=true := by decide +kernel

end
end ExactPath.IntervalExperiment.Kernel.IntervalExperimentPackedPilot
