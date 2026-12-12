import ExactPath.IntervalExperimentPackedPilotClosure8_00000
import ExactPath.IntervalExperimentKernelSharding

namespace ExactPath.IntervalExperiment.Kernel.IntervalExperimentPackedPilot
noncomputable section
set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option Elab.async false

theorem rect8_1_000003 : closureRect catalogue 8 1 ((catalogue 7).subtree [false,false,false]) ((catalogue 1).subtree [])=true :=
  rectangle_outer_node rect8_1_000004 rect8_1_000005 rect8_1_000006
theorem rect8_1_000002 : closureRect catalogue 8 1 ((catalogue 7).subtree [false,false]) ((catalogue 1).subtree [])=true :=
  rectangle_outer_node rect8_1_000003 rect8_1_000007 rect8_1_000008
theorem rect8_1_000010 : closureRect catalogue 8 1 ((catalogue 7).subtree [false,true]) ((catalogue 1).subtree [])=true :=
  rectangle_outer_node rect8_1_000011 rect8_1_000012 rect8_1_000013
theorem rect8_1_000001 : closureRect catalogue 8 1 ((catalogue 7).subtree [false]) ((catalogue 1).subtree [])=true :=
  rectangle_outer_node rect8_1_000002 rect8_1_000009 rect8_1_000010
theorem rect8_1_000016 : closureRect catalogue 8 1 ((catalogue 7).subtree [true,false]) ((catalogue 1).subtree [])=true :=
  rectangle_outer_node rect8_1_000017 rect8_1_000018 rect8_1_000019
theorem rect8_1_000021 : closureRect catalogue 8 1 ((catalogue 7).subtree [true,true]) ((catalogue 1).subtree [])=true :=
  rectangle_outer_node rect8_1_000022 rect8_1_000023 rect8_1_000024
theorem rect8_1_000015 : closureRect catalogue 8 1 ((catalogue 7).subtree [true]) ((catalogue 1).subtree [])=true :=
  rectangle_outer_node rect8_1_000016 rect8_1_000020 rect8_1_000021
theorem rect8_1_000000 : closureRect catalogue 8 1 ((catalogue 7).subtree []) ((catalogue 1).subtree [])=true :=
  rectangle_outer_node rect8_1_000001 rect8_1_000014 rect8_1_000015
theorem rect8_7_000030 : closureRect catalogue 8 7 ((catalogue 1).subtree []) ((catalogue 7).subtree [])=true :=
  rectangle_inner_node rect8_7_000031 rect8_7_000032 rect8_7_000033

end
end ExactPath.IntervalExperiment.Kernel.IntervalExperimentPackedPilot
