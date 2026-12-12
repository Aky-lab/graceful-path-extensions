import ExactPath.IntervalExperimentPackedPilotData

namespace ExactPath.IntervalExperiment.Kernel.IntervalExperimentPackedPilot
noncomputable section
set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option Elab.async false

theorem tree9_lll_root : witnessCheck catalogue 9 2973326482664061927 ⟨1,11280101403123900,0,⟨3,(2,3)⟩,false⟩=true := by decide +kernel
theorem tree9_llr_root : witnessCheck catalogue 9 4084668966783740101 ⟨1,15604330132912794,0,⟨4,(2,4)⟩,false⟩=true := by decide +kernel
theorem tree9_ll_root : witnessCheck catalogue 9 4009159123423988626 ⟨1,10682398840030038,0,⟨1,(1,4)⟩,false⟩=true := by decide +kernel
theorem tree9_lrl_root : witnessCheck catalogue 9 5199454517580920500 ⟨1,15295951224959335,0,⟨3,(3,6)⟩,false⟩=true := by decide +kernel
theorem tree9_lrr_root : witnessCheck catalogue 9 5277848045539394330 ⟨1,20536369083786479,0,⟨7,(2,7)⟩,false⟩=true := by decide +kernel
theorem tree9_lr_root : witnessCheck catalogue 9 5269182503844814243 ⟨1,20502655639942298,0,⟨8,(0,8)⟩,false⟩=true := by decide +kernel
theorem tree9_l_root : witnessCheck catalogue 9 5194268055045638819 ⟨1,15295951224959335,0,⟨2,(2,4)⟩,false⟩=true := by decide +kernel
theorem tree9_rll_root : witnessCheck catalogue 9 6453425951893240517 ⟨1,20211155367747994,0,⟨3,(1,3)⟩,false⟩=true := by decide +kernel
theorem tree9_rlr_root : witnessCheck catalogue 9 6463260744427421961 ⟨2,78721169265315,2,⟨5,(0,6)⟩,false⟩=true := by decide +kernel
theorem tree9_rl_root : witnessCheck catalogue 9 6462952422469427192 ⟨1,25147674795534319,0,⟨8,(0,8)⟩,false⟩=true := by decide +kernel
theorem tree9_rrl_root : witnessCheck catalogue 9 6541631779471665741 ⟨1,20536364721382127,0,⟨3,(3,6)⟩,false⟩=true := by decide +kernel
theorem tree9_rrr_root : witnessCheck catalogue 9 7722130452321624619 ⟨1,25130787621688525,0,⟨4,(4,7)⟩,false⟩=true := by decide +kernel
theorem tree9_rr_root : witnessCheck catalogue 9 7712874188783357432 ⟨1,25111732351769805,0,⟨3,(1,3)⟩,false⟩=true := by decide +kernel
theorem tree9_r_root : witnessCheck catalogue 9 6532699595405480781 ⟨1,20501604760988126,0,⟨2,(2,7)⟩,false⟩=true := by decide +kernel
theorem tree9_root_root : witnessCheck catalogue 9 5347829272903465379 ⟨1,15856524291976534,0,⟨3,(3,7)⟩,false⟩=true := by decide +kernel

end
end ExactPath.IntervalExperiment.Kernel.IntervalExperimentPackedPilot
