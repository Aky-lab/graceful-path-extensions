import ExactPath.IntervalExperimentPackedPilotData

namespace ExactPath.IntervalExperiment.Kernel.IntervalExperimentPackedPilot
noncomputable section
set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option Elab.async false

theorem tree4_root_sound : tree4_root.checkAll catalogue 4=true := by decide +kernel
theorem tree4_root_ordered : tree4_root.forget.check 0 1255963=true := by decide +kernel
theorem tree4_root_size : tree4_root.forget.size=2 := by decide +kernel

end
end ExactPath.IntervalExperiment.Kernel.IntervalExperimentPackedPilot
