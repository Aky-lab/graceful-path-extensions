import ExactPath.IntervalExperimentPackedPilotData

namespace ExactPath.IntervalExperiment.Kernel.IntervalExperimentPackedPilot
noncomputable section
set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option Elab.async false

theorem tree7_root_root : witnessCheck catalogue 7 59587357971090 ⟨1,161734319687,0,⟨0,(0,6)⟩,false⟩=true := by decide +kernel

end
end ExactPath.IntervalExperiment.Kernel.IntervalExperimentPackedPilot
