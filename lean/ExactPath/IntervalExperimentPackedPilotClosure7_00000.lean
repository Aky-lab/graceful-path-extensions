import ExactPath.IntervalExperimentPackedPilotData
import ExactPath.IntervalExperimentKernelRectangles

namespace ExactPath.IntervalExperiment.Kernel.IntervalExperimentPackedPilot
noncomputable section
set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option Elab.async false

theorem rect7_1_000002 : closureRect catalogue 7 1 ((catalogue 6).subtree [false,false]) ((catalogue 1).subtree [])=true := by decide +kernel
theorem rect7_1_000003 : closureRect catalogue 7 1 (KeyTree.node .nil 157388823879 .nil) ((catalogue 1).subtree [])=true := by decide +kernel
theorem rect7_1_000004 : closureRect catalogue 7 1 ((catalogue 6).subtree [false,true]) ((catalogue 1).subtree [])=true := by decide +kernel
theorem rect7_1_000005 : closureRect catalogue 7 1 (KeyTree.node .nil 161734319687 .nil) ((catalogue 1).subtree [])=true := by decide +kernel
theorem rect7_1_000006 : closureRect catalogue 7 1 ((catalogue 6).subtree [true]) ((catalogue 1).subtree [])=true := by decide +kernel
theorem rect7_2_000007 : closureRect catalogue 7 2 ((catalogue 5).subtree []) ((catalogue 2).subtree [])=true := by decide +kernel
theorem rect7_3_000008 : closureRect catalogue 7 3 ((catalogue 4).subtree []) ((catalogue 3).subtree [])=true := by decide +kernel
theorem rect7_4_000009 : closureRect catalogue 7 4 ((catalogue 3).subtree []) ((catalogue 4).subtree [])=true := by decide +kernel
theorem rect7_5_000010 : closureRect catalogue 7 5 ((catalogue 2).subtree []) ((catalogue 5).subtree [])=true := by decide +kernel
theorem rect7_6_000011 : closureRect catalogue 7 6 ((catalogue 1).subtree []) ((catalogue 6).subtree [])=true := by decide +kernel

end
end ExactPath.IntervalExperiment.Kernel.IntervalExperimentPackedPilot
