import ExactPath.IntervalExperimentPackedPilotWitness7_0000
import ExactPath.IntervalExperimentPackedPilotWitnessRoots7_0000
import ExactPath.IntervalExperimentKernelAssembly

namespace ExactPath.IntervalExperiment.Kernel.IntervalExperimentPackedPilot
noncomputable section
set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option Elab.async false

theorem tree7_root_sound : tree7_root.checkAll catalogue 7=true :=
  WitnessTree.checkAll_node tree7_l_sound tree7_root_root tree7_r_sound
theorem tree7_root_ordered : tree7_root.forget.check 0 79842595752117=true :=
  KeyTree.check_node (by decide +kernel) tree7_l_ordered tree7_r_ordered
theorem tree7_root_size : tree7_root.forget.size=65 :=
  KeyTree.size_node tree7_l_size tree7_r_size
theorem witnesses7 : (families 7).checkAll catalogue 7=true := tree7_root_sound
theorem ordered7 : (catalogue 7).check 0 79842595752117=true := tree7_root_ordered
theorem size7 : (catalogue 7).size=65 := tree7_root_size

end
end ExactPath.IntervalExperiment.Kernel.IntervalExperimentPackedPilot
