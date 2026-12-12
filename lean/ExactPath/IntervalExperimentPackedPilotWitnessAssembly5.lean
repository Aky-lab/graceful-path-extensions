import ExactPath.IntervalExperimentPackedPilotWitness5_0000
import ExactPath.IntervalExperimentKernelAssembly

namespace ExactPath.IntervalExperiment.Kernel.IntervalExperimentPackedPilot
noncomputable section
set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option Elab.async false

theorem witnesses5 : (families 5).checkAll catalogue 5=true := tree5_root_sound
theorem ordered5 : (catalogue 5).check 0 628391217=true := tree5_root_ordered
theorem size5 : (catalogue 5).size=6 := tree5_root_size

end
end ExactPath.IntervalExperiment.Kernel.IntervalExperimentPackedPilot
