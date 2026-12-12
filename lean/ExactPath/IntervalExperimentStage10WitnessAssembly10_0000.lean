import ExactPath.IntervalExperimentStage10Witness10_0000
import ExactPath.IntervalExperimentStage10WitnessPivots10_0000
import ExactPath.IntervalExperimentFastAssembly

namespace ExactPath.IntervalExperiment.Kernel.Stage10
open Finite
noncomputable section
set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option Elab.async false

theorem w10_lllll_checked : w10_lllll.checkAll catalogue 10=true :=
  FastWitnessTree.checkAll_node w10_llllll_checked w10_lllll_pivot w10_lllllr_checked
theorem w10_lllll_ordered : w10_lllll.forget.check 0 1011397967310141623264=true :=
  KeyTree.check_node (by decide +kernel) w10_llllll_ordered w10_lllllr_ordered
theorem w10_lllll_size : w10_lllll.forget.size=90 :=
  KeyTree.size_node w10_llllll_size w10_lllllr_size
theorem w10_llllr_checked : w10_llllr.checkAll catalogue 10=true :=
  FastWitnessTree.checkAll_node w10_llllrl_checked w10_llllr_pivot w10_llllrr_checked
theorem w10_llllr_ordered : w10_llllr.forget.check 1011397967310141623265 1031617983482479816723=true :=
  KeyTree.check_node (by decide +kernel) w10_llllrl_ordered w10_llllrr_ordered
theorem w10_llllr_size : w10_llllr.forget.size=90 :=
  KeyTree.size_node w10_llllrl_size w10_llllrr_size
theorem w10_llll_checked : w10_llll.checkAll catalogue 10=true :=
  FastWitnessTree.checkAll_node w10_lllll_checked w10_llll_pivot w10_llllr_checked
theorem w10_llll_ordered : w10_llll.forget.check 0 1031617983482479816723=true :=
  KeyTree.check_node (by decide +kernel) w10_lllll_ordered w10_llllr_ordered
theorem w10_llll_size : w10_llll.forget.size=181 :=
  KeyTree.size_node w10_lllll_size w10_llllr_size
theorem w10_lllrl_checked : w10_lllrl.checkAll catalogue 10=true :=
  FastWitnessTree.checkAll_node w10_lllrll_checked w10_lllrl_pivot w10_lllrlr_checked
theorem w10_lllrl_ordered : w10_lllrl.forget.check 1031617983482479816724 1068717325084117159887=true :=
  KeyTree.check_node (by decide +kernel) w10_lllrll_ordered w10_lllrlr_ordered
theorem w10_lllrl_size : w10_lllrl.forget.size=90 :=
  KeyTree.size_node w10_lllrll_size w10_lllrlr_size
theorem w10_lllrr_checked : w10_lllrr.checkAll catalogue 10=true :=
  FastWitnessTree.checkAll_node w10_lllrrl_checked w10_lllrr_pivot w10_lllrrr_checked
theorem w10_lllrr_ordered : w10_lllrr.forget.check 1068717325084117159888 1335075585565489603262=true :=
  KeyTree.check_node (by decide +kernel) w10_lllrrl_ordered w10_lllrrr_ordered
theorem w10_lllrr_size : w10_lllrr.forget.size=90 :=
  KeyTree.size_node w10_lllrrl_size w10_lllrrr_size
theorem w10_lllr_checked : w10_lllr.checkAll catalogue 10=true :=
  FastWitnessTree.checkAll_node w10_lllrl_checked w10_lllr_pivot w10_lllrr_checked
theorem w10_lllr_ordered : w10_lllr.forget.check 1031617983482479816724 1335075585565489603262=true :=
  KeyTree.check_node (by decide +kernel) w10_lllrl_ordered w10_lllrr_ordered
theorem w10_lllr_size : w10_lllr.forget.size=181 :=
  KeyTree.size_node w10_lllrl_size w10_lllrr_size
theorem w10_lll_checked : w10_lll.checkAll catalogue 10=true :=
  FastWitnessTree.checkAll_node w10_llll_checked w10_lll_pivot w10_lllr_checked
theorem w10_lll_ordered : w10_lll.forget.check 0 1335075585565489603262=true :=
  KeyTree.check_node (by decide +kernel) w10_llll_ordered w10_lllr_ordered
theorem w10_lll_size : w10_lll.forget.size=363 :=
  KeyTree.size_node w10_llll_size w10_lllr_size
theorem w10_llrll_checked : w10_llrll.checkAll catalogue 10=true :=
  FastWitnessTree.checkAll_node w10_llrlll_checked w10_llrll_pivot w10_llrllr_checked
theorem w10_llrll_ordered : w10_llrll.forget.check 1335075585565489603263 1336264452678385091108=true :=
  KeyTree.check_node (by decide +kernel) w10_llrlll_ordered w10_llrllr_ordered
theorem w10_llrll_size : w10_llrll.forget.size=90 :=
  KeyTree.size_node w10_llrlll_size w10_llrllr_size
theorem w10_llrlr_checked : w10_llrlr.checkAll catalogue 10=true :=
  FastWitnessTree.checkAll_node w10_llrlrl_checked w10_llrlr_pivot w10_llrlrr_checked
theorem w10_llrlr_ordered : w10_llrlr.forget.check 1336264452678385091109 1353144068548114565856=true :=
  KeyTree.check_node (by decide +kernel) w10_llrlrl_ordered w10_llrlrr_ordered
theorem w10_llrlr_size : w10_llrlr.forget.size=90 :=
  KeyTree.size_node w10_llrlrl_size w10_llrlrr_size
theorem w10_llrl_checked : w10_llrl.checkAll catalogue 10=true :=
  FastWitnessTree.checkAll_node w10_llrll_checked w10_llrl_pivot w10_llrlr_checked
theorem w10_llrl_ordered : w10_llrl.forget.check 1335075585565489603263 1353144068548114565856=true :=
  KeyTree.check_node (by decide +kernel) w10_llrll_ordered w10_llrlr_ordered
theorem w10_llrl_size : w10_llrl.forget.size=181 :=
  KeyTree.size_node w10_llrll_size w10_llrlr_size
theorem w10_llrrl_checked : w10_llrrl.checkAll catalogue 10=true :=
  FastWitnessTree.checkAll_node w10_llrrll_checked w10_llrrl_pivot w10_llrrlr_checked
theorem w10_llrrl_ordered : w10_llrrl.forget.check 1353144068548114565857 1356406354608340487187=true :=
  KeyTree.check_node (by decide +kernel) w10_llrrll_ordered w10_llrrlr_ordered
theorem w10_llrrl_size : w10_llrrl.forget.size=90 :=
  KeyTree.size_node w10_llrrll_size w10_llrrlr_size
theorem w10_llrrr_checked : w10_llrrr.checkAll catalogue 10=true :=
  FastWitnessTree.checkAll_node w10_llrrrl_checked w10_llrrr_pivot w10_llrrrr_checked
theorem w10_llrrr_ordered : w10_llrrr.forget.check 1356406354608340487188 1372100876125825316576=true :=
  KeyTree.check_node (by decide +kernel) w10_llrrrl_ordered w10_llrrrr_ordered
theorem w10_llrrr_size : w10_llrrr.forget.size=90 :=
  KeyTree.size_node w10_llrrrl_size w10_llrrrr_size
theorem w10_llrr_checked : w10_llrr.checkAll catalogue 10=true :=
  FastWitnessTree.checkAll_node w10_llrrl_checked w10_llrr_pivot w10_llrrr_checked
theorem w10_llrr_ordered : w10_llrr.forget.check 1353144068548114565857 1372100876125825316576=true :=
  KeyTree.check_node (by decide +kernel) w10_llrrl_ordered w10_llrrr_ordered
theorem w10_llrr_size : w10_llrr.forget.size=181 :=
  KeyTree.size_node w10_llrrl_size w10_llrrr_size
theorem w10_llr_checked : w10_llr.checkAll catalogue 10=true :=
  FastWitnessTree.checkAll_node w10_llrl_checked w10_llr_pivot w10_llrr_checked
theorem w10_llr_ordered : w10_llr.forget.check 1335075585565489603263 1372100876125825316576=true :=
  KeyTree.check_node (by decide +kernel) w10_llrl_ordered w10_llrr_ordered
theorem w10_llr_size : w10_llr.forget.size=363 :=
  KeyTree.size_node w10_llrl_size w10_llrr_size
theorem w10_ll_checked : w10_ll.checkAll catalogue 10=true :=
  FastWitnessTree.checkAll_node w10_lll_checked w10_ll_pivot w10_llr_checked
theorem w10_ll_ordered : w10_ll.forget.check 0 1372100876125825316576=true :=
  KeyTree.check_node (by decide +kernel) w10_lll_ordered w10_llr_ordered
theorem w10_ll_size : w10_ll.forget.size=727 :=
  KeyTree.size_node w10_lll_size w10_llr_size
theorem w10_lrlll_checked : w10_lrlll.checkAll catalogue 10=true :=
  FastWitnessTree.checkAll_node w10_lrllll_checked w10_lrlll_pivot w10_lrlllr_checked
theorem w10_lrlll_ordered : w10_lrlll.forget.check 1372100876125825316577 1375520520838503725672=true :=
  KeyTree.check_node (by decide +kernel) w10_lrllll_ordered w10_lrlllr_ordered
theorem w10_lrlll_size : w10_lrlll.forget.size=90 :=
  KeyTree.size_node w10_lrllll_size w10_lrlllr_size
theorem w10_lrllr_checked : w10_lrllr.checkAll catalogue 10=true :=
  FastWitnessTree.checkAll_node w10_lrllrl_checked w10_lrllr_pivot w10_lrllrr_checked
theorem w10_lrllr_ordered : w10_lrllr.forget.check 1375520520838503725673 1394473293384406393721=true :=
  KeyTree.check_node (by decide +kernel) w10_lrllrl_ordered w10_lrllrr_ordered
theorem w10_lrllr_size : w10_lrllr.forget.size=90 :=
  KeyTree.size_node w10_lrllrl_size w10_lrllrr_size
theorem w10_lrll_checked : w10_lrll.checkAll catalogue 10=true :=
  FastWitnessTree.checkAll_node w10_lrlll_checked w10_lrll_pivot w10_lrllr_checked
theorem w10_lrll_ordered : w10_lrll.forget.check 1372100876125825316577 1394473293384406393721=true :=
  KeyTree.check_node (by decide +kernel) w10_lrlll_ordered w10_lrllr_ordered
theorem w10_lrll_size : w10_lrll.forget.size=181 :=
  KeyTree.size_node w10_lrlll_size w10_lrllr_size
theorem w10_lrlrl_checked : w10_lrlrl.checkAll catalogue 10=true :=
  FastWitnessTree.checkAll_node w10_lrlrll_checked w10_lrlrl_pivot w10_lrlrlr_checked
theorem w10_lrlrl_ordered : w10_lrlrl.forget.check 1394473293384406393722 1659720497144738401077=true :=
  KeyTree.check_node (by decide +kernel) w10_lrlrll_ordered w10_lrlrlr_ordered
theorem w10_lrlrl_size : w10_lrlrl.forget.size=90 :=
  KeyTree.size_node w10_lrlrll_size w10_lrlrlr_size
theorem w10_lrlrr_checked : w10_lrlrr.checkAll catalogue 10=true :=
  FastWitnessTree.checkAll_node w10_lrlrrl_checked w10_lrlrr_pivot w10_lrlrrr_checked
theorem w10_lrlrr_ordered : w10_lrlrr.forget.check 1659720497144738401078 1660979366861186937909=true :=
  KeyTree.check_node (by decide +kernel) w10_lrlrrl_ordered w10_lrlrrr_ordered
theorem w10_lrlrr_size : w10_lrlrr.forget.size=90 :=
  KeyTree.size_node w10_lrlrrl_size w10_lrlrrr_size
theorem w10_lrlr_checked : w10_lrlr.checkAll catalogue 10=true :=
  FastWitnessTree.checkAll_node w10_lrlrl_checked w10_lrlr_pivot w10_lrlrr_checked
theorem w10_lrlr_ordered : w10_lrlr.forget.check 1394473293384406393722 1660979366861186937909=true :=
  KeyTree.check_node (by decide +kernel) w10_lrlrl_ordered w10_lrlrr_ordered
theorem w10_lrlr_size : w10_lrlr.forget.size=181 :=
  KeyTree.size_node w10_lrlrl_size w10_lrlrr_size
theorem w10_lrl_checked : w10_lrl.checkAll catalogue 10=true :=
  FastWitnessTree.checkAll_node w10_lrll_checked w10_lrl_pivot w10_lrlr_checked
theorem w10_lrl_ordered : w10_lrl.forget.check 1372100876125825316577 1660979366861186937909=true :=
  KeyTree.check_node (by decide +kernel) w10_lrll_ordered w10_lrlr_ordered
theorem w10_lrl_size : w10_lrl.forget.size=363 :=
  KeyTree.size_node w10_lrll_size w10_lrlr_size
theorem w10_lrrll_checked : w10_lrrll.checkAll catalogue 10=true :=
  FastWitnessTree.checkAll_node w10_lrrlll_checked w10_lrrll_pivot w10_lrrllr_checked
theorem w10_lrrll_ordered : w10_lrrll.forget.check 1660979366861186937910 1661057723246528173092=true :=
  KeyTree.check_node (by decide +kernel) w10_lrrlll_ordered w10_lrrllr_ordered
theorem w10_lrrll_size : w10_lrrll.forget.size=90 :=
  KeyTree.size_node w10_lrrlll_size w10_lrrllr_size
theorem w10_lrrlr_checked : w10_lrrlr.checkAll catalogue 10=true :=
  FastWitnessTree.checkAll_node w10_lrrlrl_checked w10_lrrlr_pivot w10_lrrlrr_checked
theorem w10_lrrlr_ordered : w10_lrrlr.forget.check 1661057723246528173093 1677714348152645891859=true :=
  KeyTree.check_node (by decide +kernel) w10_lrrlrl_ordered w10_lrrlrr_ordered
theorem w10_lrrlr_size : w10_lrrlr.forget.size=90 :=
  KeyTree.size_node w10_lrrlrl_size w10_lrrlrr_size
theorem w10_lrrl_checked : w10_lrrl.checkAll catalogue 10=true :=
  FastWitnessTree.checkAll_node w10_lrrll_checked w10_lrrl_pivot w10_lrrlr_checked
theorem w10_lrrl_ordered : w10_lrrl.forget.check 1660979366861186937910 1677714348152645891859=true :=
  KeyTree.check_node (by decide +kernel) w10_lrrll_ordered w10_lrrlr_ordered
theorem w10_lrrl_size : w10_lrrl.forget.size=181 :=
  KeyTree.size_node w10_lrrll_size w10_lrrlr_size
theorem w10_lrrrl_checked : w10_lrrrl.checkAll catalogue 10=true :=
  FastWitnessTree.checkAll_node w10_lrrrll_checked w10_lrrrl_pivot w10_lrrrlr_checked
theorem w10_lrrrl_ordered : w10_lrrrl.forget.check 1677714348152645891860 1679940496491028257879=true :=
  KeyTree.check_node (by decide +kernel) w10_lrrrll_ordered w10_lrrrlr_ordered
theorem w10_lrrrl_size : w10_lrrrl.forget.size=90 :=
  KeyTree.size_node w10_lrrrll_size w10_lrrrlr_size
theorem w10_lrrrr_checked : w10_lrrrr.checkAll catalogue 10=true :=
  FastWitnessTree.checkAll_node w10_lrrrrl_checked w10_lrrrr_pivot w10_lrrrrr_checked
theorem w10_lrrrr_ordered : w10_lrrrr.forget.check 1679940496491028257880 1680163244251429938024=true :=
  KeyTree.check_node (by decide +kernel) w10_lrrrrl_ordered w10_lrrrrr_ordered
theorem w10_lrrrr_size : w10_lrrrr.forget.size=90 :=
  KeyTree.size_node w10_lrrrrl_size w10_lrrrrr_size
theorem w10_lrrr_checked : w10_lrrr.checkAll catalogue 10=true :=
  FastWitnessTree.checkAll_node w10_lrrrl_checked w10_lrrr_pivot w10_lrrrr_checked
theorem w10_lrrr_ordered : w10_lrrr.forget.check 1677714348152645891860 1680163244251429938024=true :=
  KeyTree.check_node (by decide +kernel) w10_lrrrl_ordered w10_lrrrr_ordered
theorem w10_lrrr_size : w10_lrrr.forget.size=181 :=
  KeyTree.size_node w10_lrrrl_size w10_lrrrr_size
theorem w10_lrr_checked : w10_lrr.checkAll catalogue 10=true :=
  FastWitnessTree.checkAll_node w10_lrrl_checked w10_lrr_pivot w10_lrrr_checked
theorem w10_lrr_ordered : w10_lrr.forget.check 1660979366861186937910 1680163244251429938024=true :=
  KeyTree.check_node (by decide +kernel) w10_lrrl_ordered w10_lrrr_ordered
theorem w10_lrr_size : w10_lrr.forget.size=363 :=
  KeyTree.size_node w10_lrrl_size w10_lrrr_size
theorem w10_lr_checked : w10_lr.checkAll catalogue 10=true :=
  FastWitnessTree.checkAll_node w10_lrl_checked w10_lr_pivot w10_lrr_checked
theorem w10_lr_ordered : w10_lr.forget.check 1372100876125825316577 1680163244251429938024=true :=
  KeyTree.check_node (by decide +kernel) w10_lrl_ordered w10_lrr_ordered
theorem w10_lr_size : w10_lr.forget.size=727 :=
  KeyTree.size_node w10_lrl_size w10_lrr_size
theorem w10_l_checked : w10_l.checkAll catalogue 10=true :=
  FastWitnessTree.checkAll_node w10_ll_checked w10_l_pivot w10_lr_checked
theorem w10_l_ordered : w10_l.forget.check 0 1680163244251429938024=true :=
  KeyTree.check_node (by decide +kernel) w10_ll_ordered w10_lr_ordered
theorem w10_l_size : w10_l.forget.size=1455 :=
  KeyTree.size_node w10_ll_size w10_lr_size
theorem w10_rllll_checked : w10_rllll.checkAll catalogue 10=true :=
  FastWitnessTree.checkAll_node w10_rlllll_checked w10_rllll_pivot w10_rllllr_checked
theorem w10_rllll_ordered : w10_rllll.forget.check 1680163244251429938025 1681204572916424853932=true :=
  KeyTree.check_node (by decide +kernel) w10_rlllll_ordered w10_rllllr_ordered
theorem w10_rllll_size : w10_rllll.forget.size=90 :=
  KeyTree.size_node w10_rlllll_size w10_rllllr_size
theorem w10_rlllr_checked : w10_rlllr.checkAll catalogue 10=true :=
  FastWitnessTree.checkAll_node w10_rlllrl_checked w10_rlllr_pivot w10_rlllrr_checked
theorem w10_rlllr_ordered : w10_rlllr.forget.check 1681204572916424853933 1697998573908084935375=true :=
  KeyTree.check_node (by decide +kernel) w10_rlllrl_ordered w10_rlllrr_ordered
theorem w10_rlllr_size : w10_rlllr.forget.size=90 :=
  KeyTree.size_node w10_rlllrl_size w10_rlllrr_size
theorem w10_rlll_checked : w10_rlll.checkAll catalogue 10=true :=
  FastWitnessTree.checkAll_node w10_rllll_checked w10_rlll_pivot w10_rlllr_checked
theorem w10_rlll_ordered : w10_rlll.forget.check 1680163244251429938025 1697998573908084935375=true :=
  KeyTree.check_node (by decide +kernel) w10_rllll_ordered w10_rlllr_ordered
theorem w10_rlll_size : w10_rlll.forget.size=181 :=
  KeyTree.size_node w10_rllll_size w10_rlllr_size
theorem w10_rllrl_checked : w10_rllrl.checkAll catalogue 10=true :=
  FastWitnessTree.checkAll_node w10_rllrll_checked w10_rllrl_pivot w10_rllrlr_checked
theorem w10_rllrl_ordered : w10_rllrl.forget.check 1697998573908084935376 1699263235571769476388=true :=
  KeyTree.check_node (by decide +kernel) w10_rllrll_ordered w10_rllrlr_ordered
theorem w10_rllrl_size : w10_rllrl.forget.size=90 :=
  KeyTree.size_node w10_rllrll_size w10_rllrlr_size
theorem w10_rllrr_checked : w10_rllrr.checkAll catalogue 10=true :=
  FastWitnessTree.checkAll_node w10_rllrrl_checked w10_rllrr_pivot w10_rllrrr_checked
theorem w10_rllrr_ordered : w10_rllrr.forget.check 1699263235571769476389 1981171936768710343358=true :=
  KeyTree.check_node (by decide +kernel) w10_rllrrl_ordered w10_rllrrr_ordered
theorem w10_rllrr_size : w10_rllrr.forget.size=90 :=
  KeyTree.size_node w10_rllrrl_size w10_rllrrr_size
theorem w10_rllr_checked : w10_rllr.checkAll catalogue 10=true :=
  FastWitnessTree.checkAll_node w10_rllrl_checked w10_rllr_pivot w10_rllrr_checked
theorem w10_rllr_ordered : w10_rllr.forget.check 1697998573908084935376 1981171936768710343358=true :=
  KeyTree.check_node (by decide +kernel) w10_rllrl_ordered w10_rllrr_ordered
theorem w10_rllr_size : w10_rllr.forget.size=181 :=
  KeyTree.size_node w10_rllrl_size w10_rllrr_size
theorem w10_rll_checked : w10_rll.checkAll catalogue 10=true :=
  FastWitnessTree.checkAll_node w10_rlll_checked w10_rll_pivot w10_rllr_checked
theorem w10_rll_ordered : w10_rll.forget.check 1680163244251429938025 1981171936768710343358=true :=
  KeyTree.check_node (by decide +kernel) w10_rlll_ordered w10_rllr_ordered
theorem w10_rll_size : w10_rll.forget.size=363 :=
  KeyTree.size_node w10_rlll_size w10_rllr_size
theorem w10_rlrll_checked : w10_rlrll.checkAll catalogue 10=true :=
  FastWitnessTree.checkAll_node w10_rlrlll_checked w10_rlrll_pivot w10_rlrllr_checked
theorem w10_rlrll_ordered : w10_rlrll.forget.check 1981171936768710343359 1984508577882570173988=true :=
  KeyTree.check_node (by decide +kernel) w10_rlrlll_ordered w10_rlrllr_ordered
theorem w10_rlrll_size : w10_rlrll.forget.size=90 :=
  KeyTree.size_node w10_rlrlll_size w10_rlrllr_size
theorem w10_rlrlr_checked : w10_rlrlr.checkAll catalogue 10=true :=
  FastWitnessTree.checkAll_node w10_rlrlrl_checked w10_rlrlr_pivot w10_rlrlrr_checked
theorem w10_rlrlr_ordered : w10_rlrlr.forget.check 1984508577882570173989 1984661593115699715415=true :=
  KeyTree.check_node (by decide +kernel) w10_rlrlrl_ordered w10_rlrlrr_ordered
theorem w10_rlrlr_size : w10_rlrlr.forget.size=90 :=
  KeyTree.size_node w10_rlrlrl_size w10_rlrlrr_size
theorem w10_rlrl_checked : w10_rlrl.checkAll catalogue 10=true :=
  FastWitnessTree.checkAll_node w10_rlrll_checked w10_rlrl_pivot w10_rlrlr_checked
theorem w10_rlrl_ordered : w10_rlrl.forget.check 1981171936768710343359 1984661593115699715415=true :=
  KeyTree.check_node (by decide +kernel) w10_rlrll_ordered w10_rlrlr_ordered
theorem w10_rlrl_size : w10_rlrl.forget.size=181 :=
  KeyTree.size_node w10_rlrll_size w10_rlrlr_size
theorem w10_rlrrl_checked : w10_rlrrl.checkAll catalogue 10=true :=
  FastWitnessTree.checkAll_node w10_rlrrll_checked w10_rlrrl_pivot w10_rlrrlr_checked
theorem w10_rlrrl_ordered : w10_rlrrl.forget.check 1984661593115699715416 1985776972939664867944=true :=
  KeyTree.check_node (by decide +kernel) w10_rlrrll_ordered w10_rlrrlr_ordered
theorem w10_rlrrl_size : w10_rlrrl.forget.size=90 :=
  KeyTree.size_node w10_rlrrll_size w10_rlrrlr_size
theorem w10_rlrrr_checked : w10_rlrrr.checkAll catalogue 10=true :=
  FastWitnessTree.checkAll_node w10_rlrrrl_checked w10_rlrrr_pivot w10_rlrrrr_checked
theorem w10_rlrrr_ordered : w10_rlrrr.forget.check 1985776972939664867945 1985851058995124463327=true :=
  KeyTree.check_node (by decide +kernel) w10_rlrrrl_ordered w10_rlrrrr_ordered
theorem w10_rlrrr_size : w10_rlrrr.forget.size=90 :=
  KeyTree.size_node w10_rlrrrl_size w10_rlrrrr_size
theorem w10_rlrr_checked : w10_rlrr.checkAll catalogue 10=true :=
  FastWitnessTree.checkAll_node w10_rlrrl_checked w10_rlrr_pivot w10_rlrrr_checked
theorem w10_rlrr_ordered : w10_rlrr.forget.check 1984661593115699715416 1985851058995124463327=true :=
  KeyTree.check_node (by decide +kernel) w10_rlrrl_ordered w10_rlrrr_ordered
theorem w10_rlrr_size : w10_rlrr.forget.size=181 :=
  KeyTree.size_node w10_rlrrl_size w10_rlrrr_size
theorem w10_rlr_checked : w10_rlr.checkAll catalogue 10=true :=
  FastWitnessTree.checkAll_node w10_rlrl_checked w10_rlr_pivot w10_rlrr_checked
theorem w10_rlr_ordered : w10_rlr.forget.check 1981171936768710343359 1985851058995124463327=true :=
  KeyTree.check_node (by decide +kernel) w10_rlrl_ordered w10_rlrr_ordered
theorem w10_rlr_size : w10_rlr.forget.size=363 :=
  KeyTree.size_node w10_rlrl_size w10_rlrr_size
theorem w10_rl_checked : w10_rl.checkAll catalogue 10=true :=
  FastWitnessTree.checkAll_node w10_rll_checked w10_rl_pivot w10_rlr_checked
theorem w10_rl_ordered : w10_rl.forget.check 1680163244251429938025 1985851058995124463327=true :=
  KeyTree.check_node (by decide +kernel) w10_rll_ordered w10_rlr_ordered
theorem w10_rl_size : w10_rl.forget.size=727 :=
  KeyTree.size_node w10_rll_size w10_rlr_size
theorem w10_rrlll_checked : w10_rrlll.checkAll catalogue 10=true :=
  FastWitnessTree.checkAll_node w10_rrllll_checked w10_rrlll_pivot w10_rrlllr_checked
theorem w10_rrlll_ordered : w10_rrlll.forget.check 1985851058995124463328 2002577653899386705717=true :=
  KeyTree.check_node (by decide +kernel) w10_rrllll_ordered w10_rrlllr_ordered
theorem w10_rrlll_size : w10_rrlll.forget.size=90 :=
  KeyTree.size_node w10_rrllll_size w10_rrlllr_size
theorem w10_rrllr_checked : w10_rrllr.checkAll catalogue 10=true :=
  FastWitnessTree.checkAll_node w10_rrllrl_checked w10_rrllr_pivot w10_rrllrr_checked
theorem w10_rrllr_ordered : w10_rrllr.forget.check 2002577653899386705718 2004724545569155637574=true :=
  KeyTree.check_node (by decide +kernel) w10_rrllrl_ordered w10_rrllrr_ordered
theorem w10_rrllr_size : w10_rrllr.forget.size=90 :=
  KeyTree.size_node w10_rrllrl_size w10_rrllrr_size
theorem w10_rrll_checked : w10_rrll.checkAll catalogue 10=true :=
  FastWitnessTree.checkAll_node w10_rrlll_checked w10_rrll_pivot w10_rrllr_checked
theorem w10_rrll_ordered : w10_rrll.forget.check 1985851058995124463328 2004724545569155637574=true :=
  KeyTree.check_node (by decide +kernel) w10_rrlll_ordered w10_rrllr_ordered
theorem w10_rrll_size : w10_rrll.forget.size=181 :=
  KeyTree.size_node w10_rrlll_size w10_rrllr_size
theorem w10_rrlrl_checked : w10_rrlrl.checkAll catalogue 10=true :=
  FastWitnessTree.checkAll_node w10_rrlrll_checked w10_rrlrl_pivot w10_rrlrlr_checked
theorem w10_rrlrl_ordered : w10_rrlrl.forget.check 2004724545569155637575 2004882191154221040010=true :=
  KeyTree.check_node (by decide +kernel) w10_rrlrll_ordered w10_rrlrlr_ordered
theorem w10_rrlrl_size : w10_rrlrl.forget.size=90 :=
  KeyTree.size_node w10_rrlrll_size w10_rrlrlr_size
theorem w10_rrlrr_checked : w10_rrlrr.checkAll catalogue 10=true :=
  FastWitnessTree.checkAll_node w10_rrlrrl_checked w10_rrlrr_pivot w10_rrlrrr_checked
theorem w10_rrlrr_ordered : w10_rrlrr.forget.check 2004882191154221040011 2021534747384733520949=true :=
  KeyTree.check_node (by decide +kernel) w10_rrlrrl_ordered w10_rrlrrr_ordered
theorem w10_rrlrr_size : w10_rrlrr.forget.size=90 :=
  KeyTree.size_node w10_rrlrrl_size w10_rrlrrr_size
theorem w10_rrlr_checked : w10_rrlr.checkAll catalogue 10=true :=
  FastWitnessTree.checkAll_node w10_rrlrl_checked w10_rrlr_pivot w10_rrlrr_checked
theorem w10_rrlr_ordered : w10_rrlr.forget.check 2004724545569155637575 2021534747384733520949=true :=
  KeyTree.check_node (by decide +kernel) w10_rrlrl_ordered w10_rrlrr_ordered
theorem w10_rrlr_size : w10_rrlr.forget.size=181 :=
  KeyTree.size_node w10_rrlrl_size w10_rrlrr_size
theorem w10_rrl_checked : w10_rrl.checkAll catalogue 10=true :=
  FastWitnessTree.checkAll_node w10_rrll_checked w10_rrl_pivot w10_rrlr_checked
theorem w10_rrl_ordered : w10_rrl.forget.check 1985851058995124463328 2021534747384733520949=true :=
  KeyTree.check_node (by decide +kernel) w10_rrll_ordered w10_rrlr_ordered
theorem w10_rrl_size : w10_rrl.forget.size=363 :=
  KeyTree.size_node w10_rrll_size w10_rrlr_size
theorem w10_rrrll_checked : w10_rrrll.checkAll catalogue 10=true :=
  FastWitnessTree.checkAll_node w10_rrrlll_checked w10_rrrll_pivot w10_rrrllr_checked
theorem w10_rrrll_ordered : w10_rrrll.forget.check 2021534747384733520950 2307001681545582498937=true :=
  KeyTree.check_node (by decide +kernel) w10_rrrlll_ordered w10_rrrllr_ordered
theorem w10_rrrll_size : w10_rrrll.forget.size=90 :=
  KeyTree.size_node w10_rrrlll_size w10_rrrllr_size
theorem w10_rrrlr_checked : w10_rrrlr.checkAll catalogue 10=true :=
  FastWitnessTree.checkAll_node w10_rrrlrl_checked w10_rrrlr_pivot w10_rrrlrr_checked
theorem w10_rrrlr_ordered : w10_rrrlr.forget.check 2307001681545582498938 2309301303596121207690=true :=
  KeyTree.check_node (by decide +kernel) w10_rrrlrl_ordered w10_rrrlrr_ordered
theorem w10_rrrlr_size : w10_rrrlr.forget.size=90 :=
  KeyTree.size_node w10_rrrlrl_size w10_rrrlrr_size
theorem w10_rrrl_checked : w10_rrrl.checkAll catalogue 10=true :=
  FastWitnessTree.checkAll_node w10_rrrll_checked w10_rrrl_pivot w10_rrrlr_checked
theorem w10_rrrl_ordered : w10_rrrl.forget.check 2021534747384733520950 2309301303596121207690=true :=
  KeyTree.check_node (by decide +kernel) w10_rrrll_ordered w10_rrrlr_ordered
theorem w10_rrrl_size : w10_rrrl.forget.size=181 :=
  KeyTree.size_node w10_rrrll_size w10_rrrlr_size
theorem w10_rrrrl_checked : w10_rrrrl.checkAll catalogue 10=true :=
  FastWitnessTree.checkAll_node w10_rrrrll_checked w10_rrrrl_pivot w10_rrrrlr_checked
theorem w10_rrrrl_ordered : w10_rrrrl.forget.check 2309301303596121207691 2310560461440533366154=true :=
  KeyTree.check_node (by decide +kernel) w10_rrrrll_ordered w10_rrrrlr_ordered
theorem w10_rrrrl_size : w10_rrrrl.forget.size=90 :=
  KeyTree.size_node w10_rrrrll_size w10_rrrrlr_size
theorem w10_rrrrr_checked : w10_rrrrr.checkAll catalogue 10=true :=
  FastWitnessTree.checkAll_node w10_rrrrrl_checked w10_rrrrr_pivot w10_rrrrrr_checked
theorem w10_rrrrr_ordered : w10_rrrrr.forget.check 2310560461440533366155 2329675494393550981378=true :=
  KeyTree.check_node (by decide +kernel) w10_rrrrrl_ordered w10_rrrrrr_ordered
theorem w10_rrrrr_size : w10_rrrrr.forget.size=90 :=
  KeyTree.size_node w10_rrrrrl_size w10_rrrrrr_size
theorem w10_rrrr_checked : w10_rrrr.checkAll catalogue 10=true :=
  FastWitnessTree.checkAll_node w10_rrrrl_checked w10_rrrr_pivot w10_rrrrr_checked
theorem w10_rrrr_ordered : w10_rrrr.forget.check 2309301303596121207691 2329675494393550981378=true :=
  KeyTree.check_node (by decide +kernel) w10_rrrrl_ordered w10_rrrrr_ordered
theorem w10_rrrr_size : w10_rrrr.forget.size=181 :=
  KeyTree.size_node w10_rrrrl_size w10_rrrrr_size
theorem w10_rrr_checked : w10_rrr.checkAll catalogue 10=true :=
  FastWitnessTree.checkAll_node w10_rrrl_checked w10_rrr_pivot w10_rrrr_checked
theorem w10_rrr_ordered : w10_rrr.forget.check 2021534747384733520950 2329675494393550981378=true :=
  KeyTree.check_node (by decide +kernel) w10_rrrl_ordered w10_rrrr_ordered
theorem w10_rrr_size : w10_rrr.forget.size=363 :=
  KeyTree.size_node w10_rrrl_size w10_rrrr_size
theorem w10_rr_checked : w10_rr.checkAll catalogue 10=true :=
  FastWitnessTree.checkAll_node w10_rrl_checked w10_rr_pivot w10_rrr_checked
theorem w10_rr_ordered : w10_rr.forget.check 1985851058995124463328 2329675494393550981378=true :=
  KeyTree.check_node (by decide +kernel) w10_rrl_ordered w10_rrr_ordered
theorem w10_rr_size : w10_rr.forget.size=727 :=
  KeyTree.size_node w10_rrl_size w10_rrr_size
theorem w10_r_checked : w10_r.checkAll catalogue 10=true :=
  FastWitnessTree.checkAll_node w10_rl_checked w10_r_pivot w10_rr_checked
theorem w10_r_ordered : w10_r.forget.check 1680163244251429938025 2329675494393550981378=true :=
  KeyTree.check_node (by decide +kernel) w10_rl_ordered w10_rr_ordered
theorem w10_r_size : w10_r.forget.size=1455 :=
  KeyTree.size_node w10_rl_size w10_rr_size
theorem w10_root_checked : w10_root.checkAll catalogue 10=true :=
  FastWitnessTree.checkAll_node w10_l_checked w10_root_pivot w10_r_checked
theorem w10_root_ordered : w10_root.forget.check 0 2329675494393550981378=true :=
  KeyTree.check_node (by decide +kernel) w10_l_ordered w10_r_ordered
theorem w10_root_size : w10_root.forget.size=2911 :=
  KeyTree.size_node w10_l_size w10_r_size

end
end ExactPath.IntervalExperiment.Kernel.Stage10
