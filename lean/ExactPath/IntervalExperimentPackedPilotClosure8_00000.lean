import ExactPath.IntervalExperimentPackedPilotData
import ExactPath.IntervalExperimentKernelRectangles

namespace ExactPath.IntervalExperiment.Kernel.IntervalExperimentPackedPilot
noncomputable section
set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option Elab.async false

theorem rect8_1_000004 : closureRect catalogue 8 1 ((catalogue 7).subtree [false,false,false,false]) ((catalogue 1).subtree [])=true := by decide +kernel
theorem rect8_1_000005 : closureRect catalogue 8 1 (KeyTree.node .nil 24757360274271 .nil) ((catalogue 1).subtree [])=true := by decide +kernel
theorem rect8_1_000006 : closureRect catalogue 8 1 ((catalogue 7).subtree [false,false,false,true]) ((catalogue 1).subtree [])=true := by decide +kernel
theorem rect8_1_000007 : closureRect catalogue 8 1 (KeyTree.node .nil 40457907429215 .nil) ((catalogue 1).subtree [])=true := by decide +kernel
theorem rect8_1_000008 : closureRect catalogue 8 1 ((catalogue 7).subtree [false,false,true]) ((catalogue 1).subtree [])=true := by decide +kernel
theorem rect8_1_000009 : closureRect catalogue 8 1 (KeyTree.node .nil 41640171848065 .nil) ((catalogue 1).subtree [])=true := by decide +kernel
theorem rect8_1_000011 : closureRect catalogue 8 1 ((catalogue 7).subtree [false,true,false]) ((catalogue 1).subtree [])=true := by decide +kernel
theorem rect8_1_000012 : closureRect catalogue 8 1 (KeyTree.node .nil 59517302900319 .nil) ((catalogue 1).subtree [])=true := by decide +kernel
theorem rect8_1_000013 : closureRect catalogue 8 1 ((catalogue 7).subtree [false,true,true]) ((catalogue 1).subtree [])=true := by decide +kernel
theorem rect8_1_000014 : closureRect catalogue 8 1 (KeyTree.node .nil 59587357971090 .nil) ((catalogue 1).subtree [])=true := by decide +kernel
theorem rect8_1_000017 : closureRect catalogue 8 1 ((catalogue 7).subtree [true,false,false]) ((catalogue 1).subtree [])=true := by decide +kernel
theorem rect8_1_000018 : closureRect catalogue 8 1 (KeyTree.node .nil 60708461081473 .nil) ((catalogue 1).subtree [])=true := by decide +kernel
theorem rect8_1_000019 : closureRect catalogue 8 1 ((catalogue 7).subtree [true,false,true]) ((catalogue 1).subtree [])=true := by decide +kernel
theorem rect8_1_000020 : closureRect catalogue 8 1 (KeyTree.node .nil 78576936082288 .nil) ((catalogue 1).subtree [])=true := by decide +kernel
theorem rect8_1_000022 : closureRect catalogue 8 1 ((catalogue 7).subtree [true,true,false]) ((catalogue 1).subtree [])=true := by decide +kernel
theorem rect8_1_000023 : closureRect catalogue 8 1 (KeyTree.node .nil 78717062405061 .nil) ((catalogue 1).subtree [])=true := by decide +kernel
theorem rect8_1_000024 : closureRect catalogue 8 1 ((catalogue 7).subtree [true,true,true]) ((catalogue 1).subtree [])=true := by decide +kernel
theorem rect8_2_000025 : closureRect catalogue 8 2 ((catalogue 6).subtree []) ((catalogue 2).subtree [])=true := by decide +kernel
theorem rect8_3_000026 : closureRect catalogue 8 3 ((catalogue 5).subtree []) ((catalogue 3).subtree [])=true := by decide +kernel
theorem rect8_4_000027 : closureRect catalogue 8 4 ((catalogue 4).subtree []) ((catalogue 4).subtree [])=true := by decide +kernel
theorem rect8_5_000028 : closureRect catalogue 8 5 ((catalogue 3).subtree []) ((catalogue 5).subtree [])=true := by decide +kernel
theorem rect8_6_000029 : closureRect catalogue 8 6 ((catalogue 2).subtree []) ((catalogue 6).subtree [])=true := by decide +kernel
theorem rect8_7_000031 : closureRect catalogue 8 7 ((catalogue 1).subtree []) ((catalogue 7).subtree [false])=true := by decide +kernel
theorem rect8_7_000032 : closureRect catalogue 8 7 ((catalogue 1).subtree []) (KeyTree.node .nil 59587357971090 .nil)=true := by decide +kernel
theorem rect8_7_000033 : closureRect catalogue 8 7 ((catalogue 1).subtree []) ((catalogue 7).subtree [true])=true := by decide +kernel

end
end ExactPath.IntervalExperiment.Kernel.IntervalExperimentPackedPilot
