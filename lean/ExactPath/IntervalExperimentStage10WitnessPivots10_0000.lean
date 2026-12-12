import ExactPath.IntervalExperimentStage10Data

namespace ExactPath.IntervalExperiment.Kernel.Stage10
open Finite
noncomputable section
set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option Elab.async false

theorem w10_lllll_pivot : (match w10_lllll with | .nil => true | .node _ code w _ => fastWitnessCheck catalogue 10 code w)=true := by decide +kernel
theorem w10_llllr_pivot : (match w10_llllr with | .nil => true | .node _ code w _ => fastWitnessCheck catalogue 10 code w)=true := by decide +kernel
theorem w10_llll_pivot : (match w10_llll with | .nil => true | .node _ code w _ => fastWitnessCheck catalogue 10 code w)=true := by decide +kernel
theorem w10_lllrl_pivot : (match w10_lllrl with | .nil => true | .node _ code w _ => fastWitnessCheck catalogue 10 code w)=true := by decide +kernel
theorem w10_lllrr_pivot : (match w10_lllrr with | .nil => true | .node _ code w _ => fastWitnessCheck catalogue 10 code w)=true := by decide +kernel
theorem w10_lllr_pivot : (match w10_lllr with | .nil => true | .node _ code w _ => fastWitnessCheck catalogue 10 code w)=true := by decide +kernel
theorem w10_lll_pivot : (match w10_lll with | .nil => true | .node _ code w _ => fastWitnessCheck catalogue 10 code w)=true := by decide +kernel
theorem w10_llrll_pivot : (match w10_llrll with | .nil => true | .node _ code w _ => fastWitnessCheck catalogue 10 code w)=true := by decide +kernel
theorem w10_llrlr_pivot : (match w10_llrlr with | .nil => true | .node _ code w _ => fastWitnessCheck catalogue 10 code w)=true := by decide +kernel
theorem w10_llrl_pivot : (match w10_llrl with | .nil => true | .node _ code w _ => fastWitnessCheck catalogue 10 code w)=true := by decide +kernel
theorem w10_llrrl_pivot : (match w10_llrrl with | .nil => true | .node _ code w _ => fastWitnessCheck catalogue 10 code w)=true := by decide +kernel
theorem w10_llrrr_pivot : (match w10_llrrr with | .nil => true | .node _ code w _ => fastWitnessCheck catalogue 10 code w)=true := by decide +kernel
theorem w10_llrr_pivot : (match w10_llrr with | .nil => true | .node _ code w _ => fastWitnessCheck catalogue 10 code w)=true := by decide +kernel
theorem w10_llr_pivot : (match w10_llr with | .nil => true | .node _ code w _ => fastWitnessCheck catalogue 10 code w)=true := by decide +kernel
theorem w10_ll_pivot : (match w10_ll with | .nil => true | .node _ code w _ => fastWitnessCheck catalogue 10 code w)=true := by decide +kernel
theorem w10_lrlll_pivot : (match w10_lrlll with | .nil => true | .node _ code w _ => fastWitnessCheck catalogue 10 code w)=true := by decide +kernel
theorem w10_lrllr_pivot : (match w10_lrllr with | .nil => true | .node _ code w _ => fastWitnessCheck catalogue 10 code w)=true := by decide +kernel
theorem w10_lrll_pivot : (match w10_lrll with | .nil => true | .node _ code w _ => fastWitnessCheck catalogue 10 code w)=true := by decide +kernel
theorem w10_lrlrl_pivot : (match w10_lrlrl with | .nil => true | .node _ code w _ => fastWitnessCheck catalogue 10 code w)=true := by decide +kernel
theorem w10_lrlrr_pivot : (match w10_lrlrr with | .nil => true | .node _ code w _ => fastWitnessCheck catalogue 10 code w)=true := by decide +kernel
theorem w10_lrlr_pivot : (match w10_lrlr with | .nil => true | .node _ code w _ => fastWitnessCheck catalogue 10 code w)=true := by decide +kernel
theorem w10_lrl_pivot : (match w10_lrl with | .nil => true | .node _ code w _ => fastWitnessCheck catalogue 10 code w)=true := by decide +kernel
theorem w10_lrrll_pivot : (match w10_lrrll with | .nil => true | .node _ code w _ => fastWitnessCheck catalogue 10 code w)=true := by decide +kernel
theorem w10_lrrlr_pivot : (match w10_lrrlr with | .nil => true | .node _ code w _ => fastWitnessCheck catalogue 10 code w)=true := by decide +kernel
theorem w10_lrrl_pivot : (match w10_lrrl with | .nil => true | .node _ code w _ => fastWitnessCheck catalogue 10 code w)=true := by decide +kernel
theorem w10_lrrrl_pivot : (match w10_lrrrl with | .nil => true | .node _ code w _ => fastWitnessCheck catalogue 10 code w)=true := by decide +kernel
theorem w10_lrrrr_pivot : (match w10_lrrrr with | .nil => true | .node _ code w _ => fastWitnessCheck catalogue 10 code w)=true := by decide +kernel
theorem w10_lrrr_pivot : (match w10_lrrr with | .nil => true | .node _ code w _ => fastWitnessCheck catalogue 10 code w)=true := by decide +kernel
theorem w10_lrr_pivot : (match w10_lrr with | .nil => true | .node _ code w _ => fastWitnessCheck catalogue 10 code w)=true := by decide +kernel
theorem w10_lr_pivot : (match w10_lr with | .nil => true | .node _ code w _ => fastWitnessCheck catalogue 10 code w)=true := by decide +kernel
theorem w10_l_pivot : (match w10_l with | .nil => true | .node _ code w _ => fastWitnessCheck catalogue 10 code w)=true := by decide +kernel
theorem w10_rllll_pivot : (match w10_rllll with | .nil => true | .node _ code w _ => fastWitnessCheck catalogue 10 code w)=true := by decide +kernel
theorem w10_rlllr_pivot : (match w10_rlllr with | .nil => true | .node _ code w _ => fastWitnessCheck catalogue 10 code w)=true := by decide +kernel
theorem w10_rlll_pivot : (match w10_rlll with | .nil => true | .node _ code w _ => fastWitnessCheck catalogue 10 code w)=true := by decide +kernel
theorem w10_rllrl_pivot : (match w10_rllrl with | .nil => true | .node _ code w _ => fastWitnessCheck catalogue 10 code w)=true := by decide +kernel
theorem w10_rllrr_pivot : (match w10_rllrr with | .nil => true | .node _ code w _ => fastWitnessCheck catalogue 10 code w)=true := by decide +kernel
theorem w10_rllr_pivot : (match w10_rllr with | .nil => true | .node _ code w _ => fastWitnessCheck catalogue 10 code w)=true := by decide +kernel
theorem w10_rll_pivot : (match w10_rll with | .nil => true | .node _ code w _ => fastWitnessCheck catalogue 10 code w)=true := by decide +kernel
theorem w10_rlrll_pivot : (match w10_rlrll with | .nil => true | .node _ code w _ => fastWitnessCheck catalogue 10 code w)=true := by decide +kernel
theorem w10_rlrlr_pivot : (match w10_rlrlr with | .nil => true | .node _ code w _ => fastWitnessCheck catalogue 10 code w)=true := by decide +kernel
theorem w10_rlrl_pivot : (match w10_rlrl with | .nil => true | .node _ code w _ => fastWitnessCheck catalogue 10 code w)=true := by decide +kernel
theorem w10_rlrrl_pivot : (match w10_rlrrl with | .nil => true | .node _ code w _ => fastWitnessCheck catalogue 10 code w)=true := by decide +kernel
theorem w10_rlrrr_pivot : (match w10_rlrrr with | .nil => true | .node _ code w _ => fastWitnessCheck catalogue 10 code w)=true := by decide +kernel
theorem w10_rlrr_pivot : (match w10_rlrr with | .nil => true | .node _ code w _ => fastWitnessCheck catalogue 10 code w)=true := by decide +kernel
theorem w10_rlr_pivot : (match w10_rlr with | .nil => true | .node _ code w _ => fastWitnessCheck catalogue 10 code w)=true := by decide +kernel
theorem w10_rl_pivot : (match w10_rl with | .nil => true | .node _ code w _ => fastWitnessCheck catalogue 10 code w)=true := by decide +kernel
theorem w10_rrlll_pivot : (match w10_rrlll with | .nil => true | .node _ code w _ => fastWitnessCheck catalogue 10 code w)=true := by decide +kernel
theorem w10_rrllr_pivot : (match w10_rrllr with | .nil => true | .node _ code w _ => fastWitnessCheck catalogue 10 code w)=true := by decide +kernel
theorem w10_rrll_pivot : (match w10_rrll with | .nil => true | .node _ code w _ => fastWitnessCheck catalogue 10 code w)=true := by decide +kernel
theorem w10_rrlrl_pivot : (match w10_rrlrl with | .nil => true | .node _ code w _ => fastWitnessCheck catalogue 10 code w)=true := by decide +kernel
theorem w10_rrlrr_pivot : (match w10_rrlrr with | .nil => true | .node _ code w _ => fastWitnessCheck catalogue 10 code w)=true := by decide +kernel
theorem w10_rrlr_pivot : (match w10_rrlr with | .nil => true | .node _ code w _ => fastWitnessCheck catalogue 10 code w)=true := by decide +kernel
theorem w10_rrl_pivot : (match w10_rrl with | .nil => true | .node _ code w _ => fastWitnessCheck catalogue 10 code w)=true := by decide +kernel
theorem w10_rrrll_pivot : (match w10_rrrll with | .nil => true | .node _ code w _ => fastWitnessCheck catalogue 10 code w)=true := by decide +kernel
theorem w10_rrrlr_pivot : (match w10_rrrlr with | .nil => true | .node _ code w _ => fastWitnessCheck catalogue 10 code w)=true := by decide +kernel
theorem w10_rrrl_pivot : (match w10_rrrl with | .nil => true | .node _ code w _ => fastWitnessCheck catalogue 10 code w)=true := by decide +kernel
theorem w10_rrrrl_pivot : (match w10_rrrrl with | .nil => true | .node _ code w _ => fastWitnessCheck catalogue 10 code w)=true := by decide +kernel
theorem w10_rrrrr_pivot : (match w10_rrrrr with | .nil => true | .node _ code w _ => fastWitnessCheck catalogue 10 code w)=true := by decide +kernel
theorem w10_rrrr_pivot : (match w10_rrrr with | .nil => true | .node _ code w _ => fastWitnessCheck catalogue 10 code w)=true := by decide +kernel
theorem w10_rrr_pivot : (match w10_rrr with | .nil => true | .node _ code w _ => fastWitnessCheck catalogue 10 code w)=true := by decide +kernel
theorem w10_rr_pivot : (match w10_rr with | .nil => true | .node _ code w _ => fastWitnessCheck catalogue 10 code w)=true := by decide +kernel
theorem w10_r_pivot : (match w10_r with | .nil => true | .node _ code w _ => fastWitnessCheck catalogue 10 code w)=true := by decide +kernel
theorem w10_root_pivot : (match w10_root with | .nil => true | .node _ code w _ => fastWitnessCheck catalogue 10 code w)=true := by decide +kernel

end
end ExactPath.IntervalExperiment.Kernel.Stage10
