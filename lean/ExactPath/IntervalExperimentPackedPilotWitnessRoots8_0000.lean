import ExactPath.IntervalExperimentPackedPilotData

namespace ExactPath.IntervalExperiment.Kernel.IntervalExperimentPackedPilot
noncomputable section
set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option Elab.async false

theorem tree8_l_root : witnessCheck catalogue 8 15314016504581820 ⟨1,41640171848065,0,⟨3,(3,4)⟩,false⟩=true := by decide +kernel
theorem tree8_r_root : witnessCheck catalogue 8 20536364720390878 ⟨1,60774221711796,0,⟨3,(0,3)⟩,false⟩=true := by decide +kernel
theorem tree8_root_root : witnessCheck catalogue 8 20211164347373483 ⟨1,59521920055664,0,⟨2,(2,4)⟩,false⟩=true := by decide +kernel

end
end ExactPath.IntervalExperiment.Kernel.IntervalExperimentPackedPilot
