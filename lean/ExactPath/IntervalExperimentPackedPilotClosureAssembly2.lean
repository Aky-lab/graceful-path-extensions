import ExactPath.IntervalExperimentPackedPilotClosure2_00000
import ExactPath.IntervalExperimentKernelSharding

namespace ExactPath.IntervalExperiment.Kernel.IntervalExperimentPackedPilot
noncomputable section
set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option Elab.async false

theorem closed2 : closureCheck catalogue 2=true := by
  apply closure_of_rectangles
  intro size hp hl
  have h : size=1 := by omega
  subst size
  exact rect2_1_000000

end
end ExactPath.IntervalExperiment.Kernel.IntervalExperimentPackedPilot
