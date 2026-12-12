import ExactPath.IntervalExperimentPackedPilotData8_0000

namespace ExactPath.IntervalExperiment.Kernel.IntervalExperimentPackedPilot
noncomputable section
set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option Elab.async false

def tree8_l : WitnessTree := .node tree8_ll 15314016504581820 ⟨1,41640171848065,0,⟨3,(3,4)⟩,false⟩ tree8_lr
def tree8_r : WitnessTree := .node tree8_rl 20536364720390878 ⟨1,60774221711796,0,⟨3,(0,3)⟩,false⟩ tree8_rr
def tree8_root : WitnessTree := .node tree8_l 20211164347373483 ⟨1,59521920055664,0,⟨2,(2,4)⟩,false⟩ tree8_r
def family8 : WitnessTree := tree8_root

end
end ExactPath.IntervalExperiment.Kernel.IntervalExperimentPackedPilot
