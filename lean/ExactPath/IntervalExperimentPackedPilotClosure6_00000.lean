import ExactPath.IntervalExperimentPackedPilotData
import ExactPath.IntervalExperimentKernelRectangles

namespace ExactPath.IntervalExperiment.Kernel.IntervalExperimentPackedPilot
noncomputable section
set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option Elab.async false

theorem rect6_1_000000 : closureRect catalogue 6 1 ((catalogue 5).subtree []) ((catalogue 1).subtree [])=true := by decide +kernel
theorem rect6_2_000001 : closureRect catalogue 6 2 ((catalogue 4).subtree []) ((catalogue 2).subtree [])=true := by decide +kernel
theorem rect6_3_000002 : closureRect catalogue 6 3 ((catalogue 3).subtree []) ((catalogue 3).subtree [])=true := by decide +kernel
theorem rect6_4_000003 : closureRect catalogue 6 4 ((catalogue 2).subtree []) ((catalogue 4).subtree [])=true := by decide +kernel
theorem rect6_5_000004 : closureRect catalogue 6 5 ((catalogue 1).subtree []) ((catalogue 5).subtree [])=true := by decide +kernel

end
end ExactPath.IntervalExperiment.Kernel.IntervalExperimentPackedPilot
