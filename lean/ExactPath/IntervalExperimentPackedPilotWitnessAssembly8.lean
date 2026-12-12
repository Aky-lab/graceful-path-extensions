import ExactPath.IntervalExperimentPackedPilotWitness8_0000
import ExactPath.IntervalExperimentPackedPilotWitnessRoots8_0000
import ExactPath.IntervalExperimentKernelAssembly

namespace ExactPath.IntervalExperiment.Kernel.IntervalExperimentPackedPilot
noncomputable section
set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option Elab.async false

theorem tree8_l_sound : tree8_l.checkAll catalogue 8=true :=
  WitnessTree.checkAll_node tree8_ll_sound tree8_l_root tree8_lr_sound
theorem tree8_l_ordered : tree8_l.forget.check 0 20211164347373483=true :=
  KeyTree.check_node (by decide +kernel) tree8_ll_ordered tree8_lr_ordered
theorem tree8_l_size : tree8_l.forget.size=112 :=
  KeyTree.size_node tree8_ll_size tree8_lr_size
theorem tree8_r_sound : tree8_r.checkAll catalogue 8=true :=
  WitnessTree.checkAll_node tree8_rl_sound tree8_r_root tree8_rr_sound
theorem tree8_r_ordered : tree8_r.forget.check 20211164347373484 25437007191533586=true :=
  KeyTree.check_node (by decide +kernel) tree8_rl_ordered tree8_rr_ordered
theorem tree8_r_size : tree8_r.forget.size=112 :=
  KeyTree.size_node tree8_rl_size tree8_rr_size
theorem tree8_root_sound : tree8_root.checkAll catalogue 8=true :=
  WitnessTree.checkAll_node tree8_l_sound tree8_root_root tree8_r_sound
theorem tree8_root_ordered : tree8_root.forget.check 0 25437007191533586=true :=
  KeyTree.check_node (by decide +kernel) tree8_l_ordered tree8_r_ordered
theorem tree8_root_size : tree8_root.forget.size=225 :=
  KeyTree.size_node tree8_l_size tree8_r_size
theorem witnesses8 : (families 8).checkAll catalogue 8=true := tree8_root_sound
theorem ordered8 : (catalogue 8).check 0 25437007191533586=true := tree8_root_ordered
theorem size8 : (catalogue 8).size=225 := tree8_root_size

end
end ExactPath.IntervalExperiment.Kernel.IntervalExperimentPackedPilot
