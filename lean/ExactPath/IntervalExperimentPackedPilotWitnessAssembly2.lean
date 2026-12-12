import ExactPath.IntervalExperimentPackedPilotWitness2_0000
import ExactPath.IntervalExperimentKernelAssembly

namespace ExactPath.IntervalExperiment.Kernel.IntervalExperimentPackedPilot
noncomputable section
set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option Elab.async false

theorem witnesses2 : (families 2).checkAll catalogue 2=true := tree2_root_sound
theorem ordered2 : (catalogue 2).check 0 3=true := tree2_root_ordered
theorem size2 : (catalogue 2).size=1 := tree2_root_size

end
end ExactPath.IntervalExperiment.Kernel.IntervalExperimentPackedPilot
