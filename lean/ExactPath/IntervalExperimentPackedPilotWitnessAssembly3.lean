import ExactPath.IntervalExperimentPackedPilotWitness3_0000
import ExactPath.IntervalExperimentKernelAssembly

namespace ExactPath.IntervalExperiment.Kernel.IntervalExperimentPackedPilot
noncomputable section
set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option Elab.async false

theorem witnesses3 : (families 3).checkAll catalogue 3=true := tree3_root_sound
theorem ordered3 : (catalogue 3).check 0 774=true := tree3_root_ordered
theorem size3 : (catalogue 3).size=1 := tree3_root_size

end
end ExactPath.IntervalExperiment.Kernel.IntervalExperimentPackedPilot
