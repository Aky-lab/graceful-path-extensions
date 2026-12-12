import ExactPath.IntervalExperimentPackedPilotData

namespace ExactPath.IntervalExperiment.Kernel.IntervalExperimentPackedPilot
noncomputable section
set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option Elab.async false

theorem tree8_ll_sound : tree8_ll.checkAll catalogue 8=true := by decide +kernel
theorem tree8_ll_ordered : tree8_ll.forget.check 0 15314016504581820=true := by decide +kernel
theorem tree8_ll_size : tree8_ll.forget.size=56 := by decide +kernel
theorem tree8_lr_sound : tree8_lr.checkAll catalogue 8=true := by decide +kernel
theorem tree8_lr_ordered : tree8_lr.forget.check 15314016504581821 20211164347373483=true := by decide +kernel
theorem tree8_lr_size : tree8_lr.forget.size=55 := by decide +kernel
theorem tree8_rl_sound : tree8_rl.checkAll catalogue 8=true := by decide +kernel
theorem tree8_rl_ordered : tree8_rl.forget.check 20211164347373484 20536364720390878=true := by decide +kernel
theorem tree8_rl_size : tree8_rl.forget.size=56 := by decide +kernel
theorem tree8_rr_sound : tree8_rr.checkAll catalogue 8=true := by decide +kernel
theorem tree8_rr_ordered : tree8_rr.forget.check 20536364720390879 25437007191533586=true := by decide +kernel
theorem tree8_rr_size : tree8_rr.forget.size=55 := by decide +kernel

end
end ExactPath.IntervalExperiment.Kernel.IntervalExperimentPackedPilot
