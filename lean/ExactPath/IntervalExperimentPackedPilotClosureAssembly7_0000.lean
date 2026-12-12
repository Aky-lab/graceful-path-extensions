import ExactPath.IntervalExperimentPackedPilotClosure7_00000
import ExactPath.IntervalExperimentKernelSharding

namespace ExactPath.IntervalExperiment.Kernel.IntervalExperimentPackedPilot
noncomputable section
set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option Elab.async false

theorem rect7_1_000001 : closureRect catalogue 7 1 ((catalogue 6).subtree [false]) ((catalogue 1).subtree [])=true :=
  rectangle_outer_node rect7_1_000002 rect7_1_000003 rect7_1_000004
theorem rect7_1_000000 : closureRect catalogue 7 1 ((catalogue 6).subtree []) ((catalogue 1).subtree [])=true :=
  rectangle_outer_node rect7_1_000001 rect7_1_000005 rect7_1_000006

end
end ExactPath.IntervalExperiment.Kernel.IntervalExperimentPackedPilot
