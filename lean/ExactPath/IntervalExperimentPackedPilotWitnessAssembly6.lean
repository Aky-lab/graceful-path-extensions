import ExactPath.IntervalExperimentPackedPilotWitness6_0000
import ExactPath.IntervalExperimentKernelAssembly

namespace ExactPath.IntervalExperiment.Kernel.IntervalExperimentPackedPilot
noncomputable section
set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option Elab.async false

theorem witnesses6 : (families 6).checkAll catalogue 6=true := tree6_root_sound
theorem ordered6 : (catalogue 6).check 0 236218833770=true := tree6_root_ordered
theorem size6 : (catalogue 6).size=19 := tree6_root_size

end
end ExactPath.IntervalExperiment.Kernel.IntervalExperimentPackedPilot
