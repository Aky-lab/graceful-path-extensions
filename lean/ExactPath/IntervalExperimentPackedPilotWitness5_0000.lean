import ExactPath.IntervalExperimentPackedPilotData

namespace ExactPath.IntervalExperiment.Kernel.IntervalExperimentPackedPilot
noncomputable section
set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option Elab.async false

theorem tree5_root_sound : tree5_root.checkAll catalogue 5=true := by decide +kernel
theorem tree5_root_ordered : tree5_root.forget.check 0 628391217=true := by decide +kernel
theorem tree5_root_size : tree5_root.forget.size=6 := by decide +kernel

end
end ExactPath.IntervalExperiment.Kernel.IntervalExperimentPackedPilot
