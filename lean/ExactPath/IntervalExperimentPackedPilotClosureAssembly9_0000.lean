import ExactPath.IntervalExperimentPackedPilotClosure9_00000
import ExactPath.IntervalExperimentKernelSharding

namespace ExactPath.IntervalExperiment.Kernel.IntervalExperimentPackedPilot
noncomputable section
set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option Elab.async false

theorem rect9_1_000005 : closureRect catalogue 9 1 ((catalogue 8).subtree [false,false,false,false,false]) ((catalogue 1).subtree [])=true :=
  rectangle_outer_node rect9_1_000006 rect9_1_000007 rect9_1_000008
theorem rect9_1_000004 : closureRect catalogue 9 1 ((catalogue 8).subtree [false,false,false,false]) ((catalogue 1).subtree [])=true :=
  rectangle_outer_node rect9_1_000005 rect9_1_000009 rect9_1_000010
theorem rect9_1_000012 : closureRect catalogue 9 1 ((catalogue 8).subtree [false,false,false,true]) ((catalogue 1).subtree [])=true :=
  rectangle_outer_node rect9_1_000013 rect9_1_000014 rect9_1_000015
theorem rect9_1_000003 : closureRect catalogue 9 1 ((catalogue 8).subtree [false,false,false]) ((catalogue 1).subtree [])=true :=
  rectangle_outer_node rect9_1_000004 rect9_1_000011 rect9_1_000012
theorem rect9_1_000018 : closureRect catalogue 9 1 ((catalogue 8).subtree [false,false,true,false]) ((catalogue 1).subtree [])=true :=
  rectangle_outer_node rect9_1_000019 rect9_1_000020 rect9_1_000021
theorem rect9_1_000023 : closureRect catalogue 9 1 ((catalogue 8).subtree [false,false,true,true]) ((catalogue 1).subtree [])=true :=
  rectangle_outer_node rect9_1_000024 rect9_1_000025 rect9_1_000026
theorem rect9_1_000017 : closureRect catalogue 9 1 ((catalogue 8).subtree [false,false,true]) ((catalogue 1).subtree [])=true :=
  rectangle_outer_node rect9_1_000018 rect9_1_000022 rect9_1_000023
theorem rect9_1_000002 : closureRect catalogue 9 1 ((catalogue 8).subtree [false,false]) ((catalogue 1).subtree [])=true :=
  rectangle_outer_node rect9_1_000003 rect9_1_000016 rect9_1_000017
theorem rect9_1_000030 : closureRect catalogue 9 1 ((catalogue 8).subtree [false,true,false,false]) ((catalogue 1).subtree [])=true :=
  rectangle_outer_node rect9_1_000031 rect9_1_000032 rect9_1_000033
theorem rect9_1_000035 : closureRect catalogue 9 1 ((catalogue 8).subtree [false,true,false,true]) ((catalogue 1).subtree [])=true :=
  rectangle_outer_node rect9_1_000036 rect9_1_000037 rect9_1_000038
theorem rect9_1_000029 : closureRect catalogue 9 1 ((catalogue 8).subtree [false,true,false]) ((catalogue 1).subtree [])=true :=
  rectangle_outer_node rect9_1_000030 rect9_1_000034 rect9_1_000035
theorem rect9_1_000041 : closureRect catalogue 9 1 ((catalogue 8).subtree [false,true,true,false]) ((catalogue 1).subtree [])=true :=
  rectangle_outer_node rect9_1_000042 rect9_1_000043 rect9_1_000044
theorem rect9_1_000046 : closureRect catalogue 9 1 ((catalogue 8).subtree [false,true,true,true]) ((catalogue 1).subtree [])=true :=
  rectangle_outer_node rect9_1_000047 rect9_1_000048 rect9_1_000049
theorem rect9_1_000040 : closureRect catalogue 9 1 ((catalogue 8).subtree [false,true,true]) ((catalogue 1).subtree [])=true :=
  rectangle_outer_node rect9_1_000041 rect9_1_000045 rect9_1_000046
theorem rect9_1_000028 : closureRect catalogue 9 1 ((catalogue 8).subtree [false,true]) ((catalogue 1).subtree [])=true :=
  rectangle_outer_node rect9_1_000029 rect9_1_000039 rect9_1_000040
theorem rect9_1_000001 : closureRect catalogue 9 1 ((catalogue 8).subtree [false]) ((catalogue 1).subtree [])=true :=
  rectangle_outer_node rect9_1_000002 rect9_1_000027 rect9_1_000028
theorem rect9_1_000054 : closureRect catalogue 9 1 ((catalogue 8).subtree [true,false,false,false]) ((catalogue 1).subtree [])=true :=
  rectangle_outer_node rect9_1_000055 rect9_1_000056 rect9_1_000057
theorem rect9_1_000059 : closureRect catalogue 9 1 ((catalogue 8).subtree [true,false,false,true]) ((catalogue 1).subtree [])=true :=
  rectangle_outer_node rect9_1_000060 rect9_1_000061 rect9_1_000062
theorem rect9_1_000053 : closureRect catalogue 9 1 ((catalogue 8).subtree [true,false,false]) ((catalogue 1).subtree [])=true :=
  rectangle_outer_node rect9_1_000054 rect9_1_000058 rect9_1_000059
theorem rect9_1_000065 : closureRect catalogue 9 1 ((catalogue 8).subtree [true,false,true,false]) ((catalogue 1).subtree [])=true :=
  rectangle_outer_node rect9_1_000066 rect9_1_000067 rect9_1_000068
theorem rect9_1_000070 : closureRect catalogue 9 1 ((catalogue 8).subtree [true,false,true,true]) ((catalogue 1).subtree [])=true :=
  rectangle_outer_node rect9_1_000071 rect9_1_000072 rect9_1_000073
theorem rect9_1_000064 : closureRect catalogue 9 1 ((catalogue 8).subtree [true,false,true]) ((catalogue 1).subtree [])=true :=
  rectangle_outer_node rect9_1_000065 rect9_1_000069 rect9_1_000070
theorem rect9_1_000052 : closureRect catalogue 9 1 ((catalogue 8).subtree [true,false]) ((catalogue 1).subtree [])=true :=
  rectangle_outer_node rect9_1_000053 rect9_1_000063 rect9_1_000064
theorem rect9_1_000077 : closureRect catalogue 9 1 ((catalogue 8).subtree [true,true,false,false]) ((catalogue 1).subtree [])=true :=
  rectangle_outer_node rect9_1_000078 rect9_1_000079 rect9_1_000080
theorem rect9_1_000082 : closureRect catalogue 9 1 ((catalogue 8).subtree [true,true,false,true]) ((catalogue 1).subtree [])=true :=
  rectangle_outer_node rect9_1_000083 rect9_1_000084 rect9_1_000085
theorem rect9_1_000076 : closureRect catalogue 9 1 ((catalogue 8).subtree [true,true,false]) ((catalogue 1).subtree [])=true :=
  rectangle_outer_node rect9_1_000077 rect9_1_000081 rect9_1_000082
theorem rect9_1_000088 : closureRect catalogue 9 1 ((catalogue 8).subtree [true,true,true,false]) ((catalogue 1).subtree [])=true :=
  rectangle_outer_node rect9_1_000089 rect9_1_000090 rect9_1_000091
theorem rect9_1_000093 : closureRect catalogue 9 1 ((catalogue 8).subtree [true,true,true,true]) ((catalogue 1).subtree [])=true :=
  rectangle_outer_node rect9_1_000094 rect9_1_000095 rect9_1_000096
theorem rect9_1_000087 : closureRect catalogue 9 1 ((catalogue 8).subtree [true,true,true]) ((catalogue 1).subtree [])=true :=
  rectangle_outer_node rect9_1_000088 rect9_1_000092 rect9_1_000093
theorem rect9_1_000075 : closureRect catalogue 9 1 ((catalogue 8).subtree [true,true]) ((catalogue 1).subtree [])=true :=
  rectangle_outer_node rect9_1_000076 rect9_1_000086 rect9_1_000087
theorem rect9_1_000051 : closureRect catalogue 9 1 ((catalogue 8).subtree [true]) ((catalogue 1).subtree [])=true :=
  rectangle_outer_node rect9_1_000052 rect9_1_000074 rect9_1_000075
theorem rect9_1_000000 : closureRect catalogue 9 1 ((catalogue 8).subtree []) ((catalogue 1).subtree [])=true :=
  rectangle_outer_node rect9_1_000001 rect9_1_000050 rect9_1_000051
theorem rect9_2_000098 : closureRect catalogue 9 2 ((catalogue 7).subtree [false]) ((catalogue 2).subtree [])=true :=
  rectangle_outer_node rect9_2_000099 rect9_2_000100 rect9_2_000101
theorem rect9_2_000097 : closureRect catalogue 9 2 ((catalogue 7).subtree []) ((catalogue 2).subtree [])=true :=
  rectangle_outer_node rect9_2_000098 rect9_2_000102 rect9_2_000103
theorem rect9_7_000108 : closureRect catalogue 9 7 ((catalogue 2).subtree []) ((catalogue 7).subtree [])=true :=
  rectangle_inner_node rect9_7_000109 rect9_7_000110 rect9_7_000111
theorem rect9_8_000114 : closureRect catalogue 9 8 ((catalogue 1).subtree []) ((catalogue 8).subtree [false,false])=true :=
  rectangle_inner_node rect9_8_000115 rect9_8_000116 rect9_8_000117
theorem rect9_8_000119 : closureRect catalogue 9 8 ((catalogue 1).subtree []) ((catalogue 8).subtree [false,true])=true :=
  rectangle_inner_node rect9_8_000120 rect9_8_000121 rect9_8_000122
theorem rect9_8_000113 : closureRect catalogue 9 8 ((catalogue 1).subtree []) ((catalogue 8).subtree [false])=true :=
  rectangle_inner_node rect9_8_000114 rect9_8_000118 rect9_8_000119
theorem rect9_8_000125 : closureRect catalogue 9 8 ((catalogue 1).subtree []) ((catalogue 8).subtree [true,false])=true :=
  rectangle_inner_node rect9_8_000126 rect9_8_000127 rect9_8_000128
theorem rect9_8_000130 : closureRect catalogue 9 8 ((catalogue 1).subtree []) ((catalogue 8).subtree [true,true])=true :=
  rectangle_inner_node rect9_8_000131 rect9_8_000132 rect9_8_000133
theorem rect9_8_000124 : closureRect catalogue 9 8 ((catalogue 1).subtree []) ((catalogue 8).subtree [true])=true :=
  rectangle_inner_node rect9_8_000125 rect9_8_000129 rect9_8_000130
theorem rect9_8_000112 : closureRect catalogue 9 8 ((catalogue 1).subtree []) ((catalogue 8).subtree [])=true :=
  rectangle_inner_node rect9_8_000113 rect9_8_000123 rect9_8_000124

end
end ExactPath.IntervalExperiment.Kernel.IntervalExperimentPackedPilot
