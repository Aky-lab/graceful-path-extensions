import ExactPath.IntervalExperimentPackedPilotData

namespace ExactPath.IntervalExperiment.Kernel.IntervalExperimentPackedPilot
noncomputable section
set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option Elab.async false

theorem tree2_root_sound : tree2_root.checkAll catalogue 2=true := by decide +kernel
theorem tree2_root_ordered : tree2_root.forget.check 0 3=true := by decide +kernel
theorem tree2_root_size : tree2_root.forget.size=1 := by decide +kernel

end
end ExactPath.IntervalExperiment.Kernel.IntervalExperimentPackedPilot
