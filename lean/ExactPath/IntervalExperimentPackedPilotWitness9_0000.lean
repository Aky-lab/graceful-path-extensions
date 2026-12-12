import ExactPath.IntervalExperimentPackedPilotData

namespace ExactPath.IntervalExperiment.Kernel.IntervalExperimentPackedPilot
noncomputable section
set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option Elab.async false

theorem tree9_llll_sound : tree9_llll.checkAll catalogue 9=true := by decide +kernel
theorem tree9_llll_ordered : tree9_llll.forget.check 0 2973326482664061927=true := by decide +kernel
theorem tree9_llll_size : tree9_llll.forget.size=50 := by decide +kernel
theorem tree9_lllr_sound : tree9_lllr.checkAll catalogue 9=true := by decide +kernel
theorem tree9_lllr_ordered : tree9_lllr.forget.check 2973326482664061928 4009159123423988626=true := by decide +kernel
theorem tree9_lllr_size : tree9_lllr.forget.size=50 := by decide +kernel
theorem tree9_llrl_sound : tree9_llrl.checkAll catalogue 9=true := by decide +kernel
theorem tree9_llrl_ordered : tree9_llrl.forget.check 4009159123423988627 4084668966783740101=true := by decide +kernel
theorem tree9_llrl_size : tree9_llrl.forget.size=50 := by decide +kernel
theorem tree9_llrr_sound : tree9_llrr.checkAll catalogue 9=true := by decide +kernel
theorem tree9_llrr_ordered : tree9_llrr.forget.check 4084668966783740102 5194268055045638819=true := by decide +kernel
theorem tree9_llrr_size : tree9_llrr.forget.size=49 := by decide +kernel
theorem tree9_lrll_sound : tree9_lrll.checkAll catalogue 9=true := by decide +kernel
theorem tree9_lrll_ordered : tree9_lrll.forget.check 5194268055045638820 5199454517580920500=true := by decide +kernel
theorem tree9_lrll_size : tree9_lrll.forget.size=50 := by decide +kernel
theorem tree9_lrlr_sound : tree9_lrlr.checkAll catalogue 9=true := by decide +kernel
theorem tree9_lrlr_ordered : tree9_lrlr.forget.check 5199454517580920501 5269182503844814243=true := by decide +kernel
theorem tree9_lrlr_size : tree9_lrlr.forget.size=50 := by decide +kernel
theorem tree9_lrrl_sound : tree9_lrrl.checkAll catalogue 9=true := by decide +kernel
theorem tree9_lrrl_ordered : tree9_lrrl.forget.check 5269182503844814244 5277848045539394330=true := by decide +kernel
theorem tree9_lrrl_size : tree9_lrrl.forget.size=50 := by decide +kernel
theorem tree9_lrrr_sound : tree9_lrrr.checkAll catalogue 9=true := by decide +kernel
theorem tree9_lrrr_ordered : tree9_lrrr.forget.check 5277848045539394331 5347829272903465379=true := by decide +kernel
theorem tree9_lrrr_size : tree9_lrrr.forget.size=49 := by decide +kernel
theorem tree9_rlll_sound : tree9_rlll.checkAll catalogue 9=true := by decide +kernel
theorem tree9_rlll_ordered : tree9_rlll.forget.check 5347829272903465380 6453425951893240517=true := by decide +kernel
theorem tree9_rlll_size : tree9_rlll.forget.size=50 := by decide +kernel
theorem tree9_rllr_sound : tree9_rllr.checkAll catalogue 9=true := by decide +kernel
theorem tree9_rllr_ordered : tree9_rllr.forget.check 6453425951893240518 6462952422469427192=true := by decide +kernel
theorem tree9_rllr_size : tree9_rllr.forget.size=50 := by decide +kernel
theorem tree9_rlrl_sound : tree9_rlrl.checkAll catalogue 9=true := by decide +kernel
theorem tree9_rlrl_ordered : tree9_rlrl.forget.check 6462952422469427193 6463260744427421961=true := by decide +kernel
theorem tree9_rlrl_size : tree9_rlrl.forget.size=50 := by decide +kernel
theorem tree9_rlrr_sound : tree9_rlrr.checkAll catalogue 9=true := by decide +kernel
theorem tree9_rlrr_ordered : tree9_rlrr.forget.check 6463260744427421962 6532699595405480781=true := by decide +kernel
theorem tree9_rlrr_size : tree9_rlrr.forget.size=49 := by decide +kernel
theorem tree9_rrll_sound : tree9_rrll.checkAll catalogue 9=true := by decide +kernel
theorem tree9_rrll_ordered : tree9_rrll.forget.check 6532699595405480782 6541631779471665741=true := by decide +kernel
theorem tree9_rrll_size : tree9_rrll.forget.size=50 := by decide +kernel
theorem tree9_rrlr_sound : tree9_rrlr.checkAll catalogue 9=true := by decide +kernel
theorem tree9_rrlr_ordered : tree9_rrlr.forget.check 6541631779471665742 7712874188783357432=true := by decide +kernel
theorem tree9_rrlr_size : tree9_rrlr.forget.size=49 := by decide +kernel
theorem tree9_rrrl_sound : tree9_rrrl.checkAll catalogue 9=true := by decide +kernel
theorem tree9_rrrl_ordered : tree9_rrrl.forget.check 7712874188783357433 7722130452321624619=true := by decide +kernel
theorem tree9_rrrl_size : tree9_rrrl.forget.size=50 := by decide +kernel
theorem tree9_rrrr_sound : tree9_rrrr.checkAll catalogue 9=true := by decide +kernel
theorem tree9_rrrr_ordered : tree9_rrrr.forget.check 7722130452321624620 7801098020343241857=true := by decide +kernel
theorem tree9_rrrr_size : tree9_rrrr.forget.size=49 := by decide +kernel

end
end ExactPath.IntervalExperiment.Kernel.IntervalExperimentPackedPilot
