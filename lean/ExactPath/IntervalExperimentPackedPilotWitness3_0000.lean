import ExactPath.IntervalExperimentPackedPilotData

namespace ExactPath.IntervalExperiment.Kernel.IntervalExperimentPackedPilot
noncomputable section
set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option Elab.async false

theorem tree3_root_sound : tree3_root.checkAll catalogue 3=true := by decide +kernel
theorem tree3_root_ordered : tree3_root.forget.check 0 774=true := by decide +kernel
theorem tree3_root_size : tree3_root.forget.size=1 := by decide +kernel

end
end ExactPath.IntervalExperiment.Kernel.IntervalExperimentPackedPilot
