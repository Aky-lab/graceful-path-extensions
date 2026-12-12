import ExactPath.IntervalExperimentPackedPilotData
import ExactPath.IntervalExperimentKernelRectangles

namespace ExactPath.IntervalExperiment.Kernel.IntervalExperimentPackedPilot
noncomputable section
set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option Elab.async false

theorem rect9_1_000006 : closureRect catalogue 9 1 ((catalogue 8).subtree [false,false,false,false,false,false]) ((catalogue 1).subtree [])=true := by decide +kernel
theorem rect9_1_000007 : closureRect catalogue 9 1 (KeyTree.node .nil 6073379078888022 .nil) ((catalogue 1).subtree [])=true := by decide +kernel
theorem rect9_1_000008 : closureRect catalogue 9 1 ((catalogue 8).subtree [false,false,false,false,false,true]) ((catalogue 1).subtree [])=true := by decide +kernel
theorem rect9_1_000009 : closureRect catalogue 9 1 (KeyTree.node .nil 10396504342300502 .nil) ((catalogue 1).subtree [])=true := by decide +kernel
theorem rect9_1_000010 : closureRect catalogue 9 1 ((catalogue 8).subtree [false,false,false,false,true]) ((catalogue 1).subtree [])=true := by decide +kernel
theorem rect9_1_000011 : closureRect catalogue 9 1 (KeyTree.node .nil 10670061756695109 .nil) ((catalogue 1).subtree [])=true := by decide +kernel
theorem rect9_1_000013 : closureRect catalogue 9 1 ((catalogue 8).subtree [false,false,false,true,false]) ((catalogue 1).subtree [])=true := by decide +kernel
theorem rect9_1_000014 : closureRect catalogue 9 1 (KeyTree.node .nil 10701528545389466 .nil) ((catalogue 1).subtree [])=true := by decide +kernel
theorem rect9_1_000015 : closureRect catalogue 9 1 ((catalogue 8).subtree [false,false,false,true,true]) ((catalogue 1).subtree [])=true := by decide +kernel
theorem rect9_1_000016 : closureRect catalogue 9 1 (KeyTree.node .nil 10990838874483627 .nil) ((catalogue 1).subtree [])=true := by decide +kernel
theorem rect9_1_000019 : closureRect catalogue 9 1 ((catalogue 8).subtree [false,false,true,false,false]) ((catalogue 1).subtree [])=true := by decide +kernel
theorem rect9_1_000020 : closureRect catalogue 9 1 (KeyTree.node .nil 11550229660173688 .nil) ((catalogue 1).subtree [])=true := by decide +kernel
theorem rect9_1_000021 : closureRect catalogue 9 1 ((catalogue 8).subtree [false,false,true,false,true]) ((catalogue 1).subtree [])=true := by decide +kernel
theorem rect9_1_000022 : closureRect catalogue 9 1 (KeyTree.node .nil 15298259227412122 .nil) ((catalogue 1).subtree [])=true := by decide +kernel
theorem rect9_1_000024 : closureRect catalogue 9 1 ((catalogue 8).subtree [false,false,true,true,false]) ((catalogue 1).subtree [])=true := by decide +kernel
theorem rect9_1_000025 : closureRect catalogue 9 1 (KeyTree.node .nil 15313950998636442 .nil) ((catalogue 1).subtree [])=true := by decide +kernel
theorem rect9_1_000026 : closureRect catalogue 9 1 ((catalogue 8).subtree [false,false,true,true,true]) ((catalogue 1).subtree [])=true := by decide +kernel
theorem rect9_1_000027 : closureRect catalogue 9 1 (KeyTree.node .nil 15314016504581820 .nil) ((catalogue 1).subtree [])=true := by decide +kernel
theorem rect9_1_000031 : closureRect catalogue 9 1 ((catalogue 8).subtree [false,true,false,false,false]) ((catalogue 1).subtree [])=true := by decide +kernel
theorem rect9_1_000032 : closureRect catalogue 9 1 (KeyTree.node .nil 15584144948418185 .nil) ((catalogue 1).subtree [])=true := by decide +kernel
theorem rect9_1_000033 : closureRect catalogue 9 1 ((catalogue 8).subtree [false,true,false,false,true]) ((catalogue 1).subtree [])=true := by decide +kernel
theorem rect9_1_000034 : closureRect catalogue 9 1 (KeyTree.node .nil 15603204394813321 .nil) ((catalogue 1).subtree [])=true := by decide +kernel
theorem rect9_1_000036 : closureRect catalogue 9 1 ((catalogue 8).subtree [false,true,false,true,false]) ((catalogue 1).subtree [])=true := by decide +kernel
theorem rect9_1_000037 : closureRect catalogue 9 1 (KeyTree.node .nil 15618979342468540 .nil) ((catalogue 1).subtree [])=true := by decide +kernel
theorem rect9_1_000038 : closureRect catalogue 9 1 ((catalogue 8).subtree [false,true,false,true,true]) ((catalogue 1).subtree [])=true := by decide +kernel
theorem rect9_1_000039 : closureRect catalogue 9 1 (KeyTree.node .nil 15868861375311719 .nil) ((catalogue 1).subtree [])=true := by decide +kernel
theorem rect9_1_000042 : closureRect catalogue 9 1 ((catalogue 8).subtree [false,true,true,false,false]) ((catalogue 1).subtree [])=true := by decide +kernel
theorem rect9_1_000043 : closureRect catalogue 9 1 (KeyTree.node .nil 15891411001855386 .nil) ((catalogue 1).subtree [])=true := by decide +kernel
theorem rect9_1_000044 : closureRect catalogue 9 1 ((catalogue 8).subtree [false,true,true,false,true]) ((catalogue 1).subtree [])=true := by decide +kernel
theorem rect9_1_000045 : closureRect catalogue 9 1 (KeyTree.node .nil 15908298669087983 .nil) ((catalogue 1).subtree [])=true := by decide +kernel
theorem rect9_1_000047 : closureRect catalogue 9 1 ((catalogue 8).subtree [false,true,true,true,false]) ((catalogue 1).subtree [])=true := by decide +kernel
theorem rect9_1_000048 : closureRect catalogue 9 1 (KeyTree.node .nil 20195398107552376 .nil) ((catalogue 1).subtree [])=true := by decide +kernel
theorem rect9_1_000049 : closureRect catalogue 9 1 ((catalogue 8).subtree [false,true,true,true,true]) ((catalogue 1).subtree [])=true := by decide +kernel
theorem rect9_1_000050 : closureRect catalogue 9 1 (KeyTree.node .nil 20211164347373483 .nil) ((catalogue 1).subtree [])=true := by decide +kernel
theorem rect9_1_000055 : closureRect catalogue 9 1 ((catalogue 8).subtree [true,false,false,false,false]) ((catalogue 1).subtree [])=true := by decide +kernel
theorem rect9_1_000056 : closureRect catalogue 9 1 (KeyTree.node .nil 20213467732538573 .nil) ((catalogue 1).subtree [])=true := by decide +kernel
theorem rect9_1_000057 : closureRect catalogue 9 1 ((catalogue 8).subtree [true,false,false,false,true]) ((catalogue 1).subtree [])=true := by decide +kernel
theorem rect9_1_000058 : closureRect catalogue 9 1 (KeyTree.node .nil 20230289418470878 .nil) ((catalogue 1).subtree [])=true := by decide +kernel
theorem rect9_1_000060 : closureRect catalogue 9 1 ((catalogue 8).subtree [true,false,false,true,false]) ((catalogue 1).subtree [])=true := by decide +kernel
theorem rect9_1_000061 : closureRect catalogue 9 1 (KeyTree.node .nil 20231340756004028 .nil) ((catalogue 1).subtree [])=true := by decide +kernel
theorem rect9_1_000062 : closureRect catalogue 9 1 ((catalogue 8).subtree [true,false,false,true,true]) ((catalogue 1).subtree [])=true := by decide +kernel
theorem rect9_1_000063 : closureRect catalogue 9 1 (KeyTree.node .nil 20231476282145536 .nil) ((catalogue 1).subtree [])=true := by decide +kernel
theorem rect9_1_000066 : closureRect catalogue 9 1 ((catalogue 8).subtree [true,false,true,false,false]) ((catalogue 1).subtree [])=true := by decide +kernel
theorem rect9_1_000067 : closureRect catalogue 9 1 (KeyTree.node .nil 20500474660352461 .nil) ((catalogue 1).subtree [])=true := by decide +kernel
theorem rect9_1_000068 : closureRect catalogue 9 1 ((catalogue 8).subtree [true,false,true,false,true]) ((catalogue 1).subtree [])=true := by decide +kernel
theorem rect9_1_000069 : closureRect catalogue 9 1 (KeyTree.node .nil 20502655826729643 .nil) ((catalogue 1).subtree [])=true := by decide +kernel
theorem rect9_1_000071 : closureRect catalogue 9 1 ((catalogue 8).subtree [true,false,true,true,false]) ((catalogue 1).subtree [])=true := by decide +kernel
theorem rect9_1_000072 : closureRect catalogue 9 1 (KeyTree.node .nil 20519534275634893 .nil) ((catalogue 1).subtree [])=true := by decide +kernel
theorem rect9_1_000073 : closureRect catalogue 9 1 ((catalogue 8).subtree [true,false,true,true,true]) ((catalogue 1).subtree [])=true := by decide +kernel
theorem rect9_1_000074 : closureRect catalogue 9 1 (KeyTree.node .nil 20536364720390878 .nil) ((catalogue 1).subtree [])=true := by decide +kernel
theorem rect9_1_000078 : closureRect catalogue 9 1 ((catalogue 8).subtree [true,true,false,false,false]) ((catalogue 1).subtree [])=true := by decide +kernel
theorem rect9_1_000079 : closureRect catalogue 9 1 (KeyTree.node .nil 20536434792568081 .nil) ((catalogue 1).subtree [])=true := by decide +kernel
theorem rect9_1_000080 : closureRect catalogue 9 1 ((catalogue 8).subtree [true,true,false,false,true]) ((catalogue 1).subtree [])=true := by decide +kernel
theorem rect9_1_000081 : closureRect catalogue 9 1 (KeyTree.node .nil 20808717838336171 .nil) ((catalogue 1).subtree [])=true := by decide +kernel
theorem rect9_1_000083 : closureRect catalogue 9 1 ((catalogue 8).subtree [true,true,false,true,false]) ((catalogue 1).subtree [])=true := by decide +kernel
theorem rect9_1_000084 : closureRect catalogue 9 1 (KeyTree.node .nil 25109490075139516 .nil) ((catalogue 1).subtree [])=true := by decide +kernel
theorem rect9_1_000085 : closureRect catalogue 9 1 ((catalogue 8).subtree [true,true,false,true,true]) ((catalogue 1).subtree [])=true := by decide +kernel
theorem rect9_1_000086 : closureRect catalogue 9 1 (KeyTree.node .nil 25128610799881950 .nil) ((catalogue 1).subtree [])=true := by decide +kernel
theorem rect9_1_000089 : closureRect catalogue 9 1 ((catalogue 8).subtree [true,true,true,false,false]) ((catalogue 1).subtree [])=true := by decide +kernel
theorem rect9_1_000090 : closureRect catalogue 9 1 (KeyTree.node .nil 25129736538906368 .nil) ((catalogue 1).subtree [])=true := by decide +kernel
theorem rect9_1_000091 : closureRect catalogue 9 1 ((catalogue 8).subtree [true,true,true,false,true]) ((catalogue 1).subtree [])=true := by decide +kernel
theorem rect9_1_000092 : closureRect catalogue 9 1 (KeyTree.node .nil 25147674796525568 .nil) ((catalogue 1).subtree [])=true := by decide +kernel
theorem rect9_1_000094 : closureRect catalogue 9 1 ((catalogue 8).subtree [true,true,true,true,false]) ((catalogue 1).subtree [])=true := by decide +kernel
theorem rect9_1_000095 : closureRect catalogue 9 1 (KeyTree.node .nil 25148870095449856 .nil) ((catalogue 1).subtree [])=true := by decide +kernel
theorem rect9_1_000096 : closureRect catalogue 9 1 ((catalogue 8).subtree [true,true,true,true,true]) ((catalogue 1).subtree [])=true := by decide +kernel
theorem rect9_2_000099 : closureRect catalogue 9 2 ((catalogue 7).subtree [false,false]) ((catalogue 2).subtree [])=true := by decide +kernel
theorem rect9_2_000100 : closureRect catalogue 9 2 (KeyTree.node .nil 41640171848065 .nil) ((catalogue 2).subtree [])=true := by decide +kernel
theorem rect9_2_000101 : closureRect catalogue 9 2 ((catalogue 7).subtree [false,true]) ((catalogue 2).subtree [])=true := by decide +kernel
theorem rect9_2_000102 : closureRect catalogue 9 2 (KeyTree.node .nil 59587357971090 .nil) ((catalogue 2).subtree [])=true := by decide +kernel
theorem rect9_2_000103 : closureRect catalogue 9 2 ((catalogue 7).subtree [true]) ((catalogue 2).subtree [])=true := by decide +kernel
theorem rect9_3_000104 : closureRect catalogue 9 3 ((catalogue 6).subtree []) ((catalogue 3).subtree [])=true := by decide +kernel
theorem rect9_4_000105 : closureRect catalogue 9 4 ((catalogue 5).subtree []) ((catalogue 4).subtree [])=true := by decide +kernel
theorem rect9_5_000106 : closureRect catalogue 9 5 ((catalogue 4).subtree []) ((catalogue 5).subtree [])=true := by decide +kernel
theorem rect9_6_000107 : closureRect catalogue 9 6 ((catalogue 3).subtree []) ((catalogue 6).subtree [])=true := by decide +kernel
theorem rect9_7_000109 : closureRect catalogue 9 7 ((catalogue 2).subtree []) ((catalogue 7).subtree [false])=true := by decide +kernel
theorem rect9_7_000110 : closureRect catalogue 9 7 ((catalogue 2).subtree []) (KeyTree.node .nil 59587357971090 .nil)=true := by decide +kernel
theorem rect9_7_000111 : closureRect catalogue 9 7 ((catalogue 2).subtree []) ((catalogue 7).subtree [true])=true := by decide +kernel
theorem rect9_8_000115 : closureRect catalogue 9 8 ((catalogue 1).subtree []) ((catalogue 8).subtree [false,false,false])=true := by decide +kernel
theorem rect9_8_000116 : closureRect catalogue 9 8 ((catalogue 1).subtree []) (KeyTree.node .nil 10990838874483627 .nil)=true := by decide +kernel
theorem rect9_8_000117 : closureRect catalogue 9 8 ((catalogue 1).subtree []) ((catalogue 8).subtree [false,false,true])=true := by decide +kernel
theorem rect9_8_000118 : closureRect catalogue 9 8 ((catalogue 1).subtree []) (KeyTree.node .nil 15314016504581820 .nil)=true := by decide +kernel
theorem rect9_8_000120 : closureRect catalogue 9 8 ((catalogue 1).subtree []) ((catalogue 8).subtree [false,true,false])=true := by decide +kernel
theorem rect9_8_000121 : closureRect catalogue 9 8 ((catalogue 1).subtree []) (KeyTree.node .nil 15868861375311719 .nil)=true := by decide +kernel
theorem rect9_8_000122 : closureRect catalogue 9 8 ((catalogue 1).subtree []) ((catalogue 8).subtree [false,true,true])=true := by decide +kernel
theorem rect9_8_000123 : closureRect catalogue 9 8 ((catalogue 1).subtree []) (KeyTree.node .nil 20211164347373483 .nil)=true := by decide +kernel
theorem rect9_8_000126 : closureRect catalogue 9 8 ((catalogue 1).subtree []) ((catalogue 8).subtree [true,false,false])=true := by decide +kernel
theorem rect9_8_000127 : closureRect catalogue 9 8 ((catalogue 1).subtree []) (KeyTree.node .nil 20231476282145536 .nil)=true := by decide +kernel
theorem rect9_8_000128 : closureRect catalogue 9 8 ((catalogue 1).subtree []) ((catalogue 8).subtree [true,false,true])=true := by decide +kernel
theorem rect9_8_000129 : closureRect catalogue 9 8 ((catalogue 1).subtree []) (KeyTree.node .nil 20536364720390878 .nil)=true := by decide +kernel
theorem rect9_8_000131 : closureRect catalogue 9 8 ((catalogue 1).subtree []) ((catalogue 8).subtree [true,true,false])=true := by decide +kernel
theorem rect9_8_000132 : closureRect catalogue 9 8 ((catalogue 1).subtree []) (KeyTree.node .nil 25128610799881950 .nil)=true := by decide +kernel
theorem rect9_8_000133 : closureRect catalogue 9 8 ((catalogue 1).subtree []) ((catalogue 8).subtree [true,true,true])=true := by decide +kernel

end
end ExactPath.IntervalExperiment.Kernel.IntervalExperimentPackedPilot
