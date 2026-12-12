import ExactPath.IntervalExperimentPackedPilotData

namespace ExactPath.IntervalExperiment.Kernel.IntervalExperimentPackedPilot
noncomputable section
set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option Elab.async false

theorem tree7_l_sound : tree7_l.checkAll catalogue 7=true := by decide +kernel
theorem tree7_l_ordered : tree7_l.forget.check 0 59587357971090=true := by decide +kernel
theorem tree7_l_size : tree7_l.forget.size=32 := by decide +kernel
theorem tree7_r_sound : tree7_r.checkAll catalogue 7=true := by decide +kernel
theorem tree7_r_ordered : tree7_r.forget.check 59587357971091 79842595752117=true := by decide +kernel
theorem tree7_r_size : tree7_r.forget.size=32 := by decide +kernel

end
end ExactPath.IntervalExperiment.Kernel.IntervalExperimentPackedPilot
