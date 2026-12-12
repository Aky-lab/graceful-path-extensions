import ExactPath.IntervalExperimentPackedPilotData

namespace ExactPath.IntervalExperiment.Kernel.IntervalExperimentPackedPilot
noncomputable section
set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option Elab.async false

theorem tree6_root_sound : tree6_root.checkAll catalogue 6=true := by decide +kernel
theorem tree6_root_ordered : tree6_root.forget.check 0 236218833770=true := by decide +kernel
theorem tree6_root_size : tree6_root.forget.size=19 := by decide +kernel

end
end ExactPath.IntervalExperiment.Kernel.IntervalExperimentPackedPilot
