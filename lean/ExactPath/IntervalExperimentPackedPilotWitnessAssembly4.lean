import ExactPath.IntervalExperimentPackedPilotWitness4_0000
import ExactPath.IntervalExperimentKernelAssembly

namespace ExactPath.IntervalExperiment.Kernel.IntervalExperimentPackedPilot
noncomputable section
set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option Elab.async false

theorem witnesses4 : (families 4).checkAll catalogue 4=true := tree4_root_sound
theorem ordered4 : (catalogue 4).check 0 1255963=true := tree4_root_ordered
theorem size4 : (catalogue 4).size=2 := tree4_root_size

end
end ExactPath.IntervalExperiment.Kernel.IntervalExperimentPackedPilot
