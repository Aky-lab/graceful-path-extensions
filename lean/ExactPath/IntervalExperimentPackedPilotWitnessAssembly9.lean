import ExactPath.IntervalExperimentPackedPilotWitness9_0000
import ExactPath.IntervalExperimentPackedPilotWitnessRoots9_0000
import ExactPath.IntervalExperimentKernelAssembly

namespace ExactPath.IntervalExperiment.Kernel.IntervalExperimentPackedPilot
noncomputable section
set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option Elab.async false

theorem tree9_lll_sound : tree9_lll.checkAll catalogue 9=true :=
  WitnessTree.checkAll_node tree9_llll_sound tree9_lll_root tree9_lllr_sound
theorem tree9_lll_ordered : tree9_lll.forget.check 0 4009159123423988626=true :=
  KeyTree.check_node (by decide +kernel) tree9_llll_ordered tree9_lllr_ordered
theorem tree9_lll_size : tree9_lll.forget.size=101 :=
  KeyTree.size_node tree9_llll_size tree9_lllr_size
theorem tree9_llr_sound : tree9_llr.checkAll catalogue 9=true :=
  WitnessTree.checkAll_node tree9_llrl_sound tree9_llr_root tree9_llrr_sound
theorem tree9_llr_ordered : tree9_llr.forget.check 4009159123423988627 5194268055045638819=true :=
  KeyTree.check_node (by decide +kernel) tree9_llrl_ordered tree9_llrr_ordered
theorem tree9_llr_size : tree9_llr.forget.size=100 :=
  KeyTree.size_node tree9_llrl_size tree9_llrr_size
theorem tree9_ll_sound : tree9_ll.checkAll catalogue 9=true :=
  WitnessTree.checkAll_node tree9_lll_sound tree9_ll_root tree9_llr_sound
theorem tree9_ll_ordered : tree9_ll.forget.check 0 5194268055045638819=true :=
  KeyTree.check_node (by decide +kernel) tree9_lll_ordered tree9_llr_ordered
theorem tree9_ll_size : tree9_ll.forget.size=202 :=
  KeyTree.size_node tree9_lll_size tree9_llr_size
theorem tree9_lrl_sound : tree9_lrl.checkAll catalogue 9=true :=
  WitnessTree.checkAll_node tree9_lrll_sound tree9_lrl_root tree9_lrlr_sound
theorem tree9_lrl_ordered : tree9_lrl.forget.check 5194268055045638820 5269182503844814243=true :=
  KeyTree.check_node (by decide +kernel) tree9_lrll_ordered tree9_lrlr_ordered
theorem tree9_lrl_size : tree9_lrl.forget.size=101 :=
  KeyTree.size_node tree9_lrll_size tree9_lrlr_size
theorem tree9_lrr_sound : tree9_lrr.checkAll catalogue 9=true :=
  WitnessTree.checkAll_node tree9_lrrl_sound tree9_lrr_root tree9_lrrr_sound
theorem tree9_lrr_ordered : tree9_lrr.forget.check 5269182503844814244 5347829272903465379=true :=
  KeyTree.check_node (by decide +kernel) tree9_lrrl_ordered tree9_lrrr_ordered
theorem tree9_lrr_size : tree9_lrr.forget.size=100 :=
  KeyTree.size_node tree9_lrrl_size tree9_lrrr_size
theorem tree9_lr_sound : tree9_lr.checkAll catalogue 9=true :=
  WitnessTree.checkAll_node tree9_lrl_sound tree9_lr_root tree9_lrr_sound
theorem tree9_lr_ordered : tree9_lr.forget.check 5194268055045638820 5347829272903465379=true :=
  KeyTree.check_node (by decide +kernel) tree9_lrl_ordered tree9_lrr_ordered
theorem tree9_lr_size : tree9_lr.forget.size=202 :=
  KeyTree.size_node tree9_lrl_size tree9_lrr_size
theorem tree9_l_sound : tree9_l.checkAll catalogue 9=true :=
  WitnessTree.checkAll_node tree9_ll_sound tree9_l_root tree9_lr_sound
theorem tree9_l_ordered : tree9_l.forget.check 0 5347829272903465379=true :=
  KeyTree.check_node (by decide +kernel) tree9_ll_ordered tree9_lr_ordered
theorem tree9_l_size : tree9_l.forget.size=405 :=
  KeyTree.size_node tree9_ll_size tree9_lr_size
theorem tree9_rll_sound : tree9_rll.checkAll catalogue 9=true :=
  WitnessTree.checkAll_node tree9_rlll_sound tree9_rll_root tree9_rllr_sound
theorem tree9_rll_ordered : tree9_rll.forget.check 5347829272903465380 6462952422469427192=true :=
  KeyTree.check_node (by decide +kernel) tree9_rlll_ordered tree9_rllr_ordered
theorem tree9_rll_size : tree9_rll.forget.size=101 :=
  KeyTree.size_node tree9_rlll_size tree9_rllr_size
theorem tree9_rlr_sound : tree9_rlr.checkAll catalogue 9=true :=
  WitnessTree.checkAll_node tree9_rlrl_sound tree9_rlr_root tree9_rlrr_sound
theorem tree9_rlr_ordered : tree9_rlr.forget.check 6462952422469427193 6532699595405480781=true :=
  KeyTree.check_node (by decide +kernel) tree9_rlrl_ordered tree9_rlrr_ordered
theorem tree9_rlr_size : tree9_rlr.forget.size=100 :=
  KeyTree.size_node tree9_rlrl_size tree9_rlrr_size
theorem tree9_rl_sound : tree9_rl.checkAll catalogue 9=true :=
  WitnessTree.checkAll_node tree9_rll_sound tree9_rl_root tree9_rlr_sound
theorem tree9_rl_ordered : tree9_rl.forget.check 5347829272903465380 6532699595405480781=true :=
  KeyTree.check_node (by decide +kernel) tree9_rll_ordered tree9_rlr_ordered
theorem tree9_rl_size : tree9_rl.forget.size=202 :=
  KeyTree.size_node tree9_rll_size tree9_rlr_size
theorem tree9_rrl_sound : tree9_rrl.checkAll catalogue 9=true :=
  WitnessTree.checkAll_node tree9_rrll_sound tree9_rrl_root tree9_rrlr_sound
theorem tree9_rrl_ordered : tree9_rrl.forget.check 6532699595405480782 7712874188783357432=true :=
  KeyTree.check_node (by decide +kernel) tree9_rrll_ordered tree9_rrlr_ordered
theorem tree9_rrl_size : tree9_rrl.forget.size=100 :=
  KeyTree.size_node tree9_rrll_size tree9_rrlr_size
theorem tree9_rrr_sound : tree9_rrr.checkAll catalogue 9=true :=
  WitnessTree.checkAll_node tree9_rrrl_sound tree9_rrr_root tree9_rrrr_sound
theorem tree9_rrr_ordered : tree9_rrr.forget.check 7712874188783357433 7801098020343241857=true :=
  KeyTree.check_node (by decide +kernel) tree9_rrrl_ordered tree9_rrrr_ordered
theorem tree9_rrr_size : tree9_rrr.forget.size=100 :=
  KeyTree.size_node tree9_rrrl_size tree9_rrrr_size
theorem tree9_rr_sound : tree9_rr.checkAll catalogue 9=true :=
  WitnessTree.checkAll_node tree9_rrl_sound tree9_rr_root tree9_rrr_sound
theorem tree9_rr_ordered : tree9_rr.forget.check 6532699595405480782 7801098020343241857=true :=
  KeyTree.check_node (by decide +kernel) tree9_rrl_ordered tree9_rrr_ordered
theorem tree9_rr_size : tree9_rr.forget.size=201 :=
  KeyTree.size_node tree9_rrl_size tree9_rrr_size
theorem tree9_r_sound : tree9_r.checkAll catalogue 9=true :=
  WitnessTree.checkAll_node tree9_rl_sound tree9_r_root tree9_rr_sound
theorem tree9_r_ordered : tree9_r.forget.check 5347829272903465380 7801098020343241857=true :=
  KeyTree.check_node (by decide +kernel) tree9_rl_ordered tree9_rr_ordered
theorem tree9_r_size : tree9_r.forget.size=404 :=
  KeyTree.size_node tree9_rl_size tree9_rr_size
theorem tree9_root_sound : tree9_root.checkAll catalogue 9=true :=
  WitnessTree.checkAll_node tree9_l_sound tree9_root_root tree9_r_sound
theorem tree9_root_ordered : tree9_root.forget.check 0 7801098020343241857=true :=
  KeyTree.check_node (by decide +kernel) tree9_l_ordered tree9_r_ordered
theorem tree9_root_size : tree9_root.forget.size=810 :=
  KeyTree.size_node tree9_l_size tree9_r_size
theorem witnesses9 : (families 9).checkAll catalogue 9=true := tree9_root_sound
theorem ordered9 : (catalogue 9).check 0 7801098020343241857=true := tree9_root_ordered
theorem size9 : (catalogue 9).size=810 := tree9_root_size

end
end ExactPath.IntervalExperiment.Kernel.IntervalExperimentPackedPilot
