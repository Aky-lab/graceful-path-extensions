import ExactPath.IntervalExperimentStage10Data
import ExactPath.IntervalExperimentBitsetTransforms

namespace ExactPath.IntervalExperiment.Kernel.Stage10
open Finite
noncomputable section
set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option Elab.async false

theorem fastRect10_1_0000386 : shiftRectangle masks 10 1 ((catalogue 9).subtree [true,true,true,true,true,false,false]) ((catalogue 1).subtree [])=true := by decide +kernel
theorem fastRect10_1_0000387 : shiftRectangle masks 10 1 (KeyTree.node .nil 7726758653934009455 .nil) ((catalogue 1).subtree [])=true := by decide +kernel
theorem fastRect10_1_0000388 : shiftRectangle masks 10 1 ((catalogue 9).subtree [true,true,true,true,true,false,true]) ((catalogue 1).subtree [])=true := by decide +kernel
theorem fastRect10_1_0000389 : shiftRectangle masks 10 1 (KeyTree.node .nil 7727046860540126319 .nil) ((catalogue 1).subtree [])=true := by decide +kernel
theorem fastRect10_1_0000391 : shiftRectangle masks 10 1 ((catalogue 9).subtree [true,true,true,true,true,true,false]) ((catalogue 1).subtree [])=true := by decide +kernel
theorem fastRect10_1_0000392 : shiftRectangle masks 10 1 (KeyTree.node .nil 7796180564639513899 .nil) ((catalogue 1).subtree [])=true := by decide +kernel
theorem fastRect10_1_0000393 : shiftRectangle masks 10 1 ((catalogue 9).subtree [true,true,true,true,true,true,true]) ((catalogue 1).subtree [])=true := by decide +kernel
theorem fastRect10_2_0000004 : shiftRectangle masks 10 2 ((catalogue 8).subtree [false,false,false,false]) ((catalogue 2).subtree [])=true := by decide +kernel
theorem fastRect10_2_0000005 : shiftRectangle masks 10 2 (KeyTree.node .nil 10670061756695109 .nil) ((catalogue 2).subtree [])=true := by decide +kernel
theorem fastRect10_2_0000006 : shiftRectangle masks 10 2 ((catalogue 8).subtree [false,false,false,true]) ((catalogue 2).subtree [])=true := by decide +kernel
theorem fastRect10_2_0000007 : shiftRectangle masks 10 2 (KeyTree.node .nil 10990838874483627 .nil) ((catalogue 2).subtree [])=true := by decide +kernel
theorem fastRect10_2_0000009 : shiftRectangle masks 10 2 ((catalogue 8).subtree [false,false,true,false]) ((catalogue 2).subtree [])=true := by decide +kernel
theorem fastRect10_2_0000010 : shiftRectangle masks 10 2 (KeyTree.node .nil 15298259227412122 .nil) ((catalogue 2).subtree [])=true := by decide +kernel
theorem fastRect10_2_0000011 : shiftRectangle masks 10 2 ((catalogue 8).subtree [false,false,true,true]) ((catalogue 2).subtree [])=true := by decide +kernel
theorem fastRect10_2_0000012 : shiftRectangle masks 10 2 (KeyTree.node .nil 15314016504581820 .nil) ((catalogue 2).subtree [])=true := by decide +kernel
theorem fastRect10_2_0000015 : shiftRectangle masks 10 2 ((catalogue 8).subtree [false,true,false,false]) ((catalogue 2).subtree [])=true := by decide +kernel
theorem fastRect10_2_0000016 : shiftRectangle masks 10 2 (KeyTree.node .nil 15603204394813321 .nil) ((catalogue 2).subtree [])=true := by decide +kernel
theorem fastRect10_2_0000017 : shiftRectangle masks 10 2 ((catalogue 8).subtree [false,true,false,true]) ((catalogue 2).subtree [])=true := by decide +kernel
theorem fastRect10_2_0000018 : shiftRectangle masks 10 2 (KeyTree.node .nil 15868861375311719 .nil) ((catalogue 2).subtree [])=true := by decide +kernel
theorem fastRect10_2_0000019 : shiftRectangle masks 10 2 ((catalogue 8).subtree [false,true,true]) ((catalogue 2).subtree [])=true := by decide +kernel
theorem fastRect10_2_0000020 : shiftRectangle masks 10 2 (KeyTree.node .nil 20211164347373483 .nil) ((catalogue 2).subtree [])=true := by decide +kernel
theorem fastRect10_2_0000023 : shiftRectangle masks 10 2 ((catalogue 8).subtree [true,false,false]) ((catalogue 2).subtree [])=true := by decide +kernel
theorem fastRect10_2_0000024 : shiftRectangle masks 10 2 (KeyTree.node .nil 20231476282145536 .nil) ((catalogue 2).subtree [])=true := by decide +kernel
theorem fastRect10_2_0000025 : shiftRectangle masks 10 2 ((catalogue 8).subtree [true,false,true]) ((catalogue 2).subtree [])=true := by decide +kernel
theorem fastRect10_2_0000026 : shiftRectangle masks 10 2 (KeyTree.node .nil 20536364720390878 .nil) ((catalogue 2).subtree [])=true := by decide +kernel
theorem fastRect10_2_0000028 : shiftRectangle masks 10 2 ((catalogue 8).subtree [true,true,false]) ((catalogue 2).subtree [])=true := by decide +kernel
theorem fastRect10_2_0000029 : shiftRectangle masks 10 2 (KeyTree.node .nil 25128610799881950 .nil) ((catalogue 2).subtree [])=true := by decide +kernel
theorem fastRect10_2_0000030 : shiftRectangle masks 10 2 ((catalogue 8).subtree [true,true,true]) ((catalogue 2).subtree [])=true := by decide +kernel
theorem fastRect10_3_0000002 : shiftRectangle masks 10 3 ((catalogue 7).subtree [false,false]) ((catalogue 3).subtree [])=true := by decide +kernel
theorem fastRect10_3_0000003 : shiftRectangle masks 10 3 (KeyTree.node .nil 41640171848065 .nil) ((catalogue 3).subtree [])=true := by decide +kernel
theorem fastRect10_3_0000004 : shiftRectangle masks 10 3 ((catalogue 7).subtree [false,true]) ((catalogue 3).subtree [])=true := by decide +kernel
theorem fastRect10_3_0000005 : shiftRectangle masks 10 3 (KeyTree.node .nil 59587357971090 .nil) ((catalogue 3).subtree [])=true := by decide +kernel
theorem fastRect10_3_0000006 : shiftRectangle masks 10 3 ((catalogue 7).subtree [true]) ((catalogue 3).subtree [])=true := by decide +kernel
theorem fastRect10_4_0000002 : shiftRectangle masks 10 4 ((catalogue 6).subtree [false,false]) ((catalogue 4).subtree [])=true := by decide +kernel
theorem fastRect10_4_0000003 : shiftRectangle masks 10 4 (KeyTree.node .nil 157388823879 .nil) ((catalogue 4).subtree [])=true := by decide +kernel
theorem fastRect10_4_0000004 : shiftRectangle masks 10 4 ((catalogue 6).subtree [false,true]) ((catalogue 4).subtree [])=true := by decide +kernel
theorem fastRect10_4_0000005 : shiftRectangle masks 10 4 (KeyTree.node .nil 161734319687 .nil) ((catalogue 4).subtree [])=true := by decide +kernel
theorem fastRect10_4_0000006 : shiftRectangle masks 10 4 ((catalogue 6).subtree [true]) ((catalogue 4).subtree [])=true := by decide +kernel
theorem fastRect10_5_0000002 : shiftRectangle masks 10 5 ((catalogue 5).subtree [false]) ((catalogue 5).subtree [false])=true := by decide +kernel
theorem fastRect10_5_0000003 : shiftRectangle masks 10 5 ((catalogue 5).subtree [false]) (KeyTree.node .nil 612407617 .nil)=true := by decide +kernel
theorem fastRect10_5_0000004 : shiftRectangle masks 10 5 ((catalogue 5).subtree [false]) ((catalogue 5).subtree [true])=true := by decide +kernel
theorem fastRect10_5_0000005 : shiftRectangle masks 10 5 (KeyTree.node .nil 612407617 .nil) ((catalogue 5).subtree [])=true := by decide +kernel
theorem fastRect10_5_0000006 : shiftRectangle masks 10 5 ((catalogue 5).subtree [true]) ((catalogue 5).subtree [])=true := by decide +kernel
theorem fastRect10_6_0000002 : shiftRectangle masks 10 6 ((catalogue 4).subtree []) ((catalogue 6).subtree [false,false])=true := by decide +kernel
theorem fastRect10_6_0000003 : shiftRectangle masks 10 6 ((catalogue 4).subtree []) (KeyTree.node .nil 157388823879 .nil)=true := by decide +kernel
theorem fastRect10_6_0000004 : shiftRectangle masks 10 6 ((catalogue 4).subtree []) ((catalogue 6).subtree [false,true])=true := by decide +kernel
theorem fastRect10_6_0000005 : shiftRectangle masks 10 6 ((catalogue 4).subtree []) (KeyTree.node .nil 161734319687 .nil)=true := by decide +kernel
theorem fastRect10_6_0000007 : shiftRectangle masks 10 6 ((catalogue 4).subtree []) ((catalogue 6).subtree [true,false])=true := by decide +kernel
theorem fastRect10_6_0000008 : shiftRectangle masks 10 6 ((catalogue 4).subtree []) (KeyTree.node .nil 231584769624 .nil)=true := by decide +kernel
theorem fastRect10_6_0000009 : shiftRectangle masks 10 6 ((catalogue 4).subtree []) ((catalogue 6).subtree [true,true])=true := by decide +kernel
theorem fastRect10_7_0000002 : shiftRectangle masks 10 7 ((catalogue 3).subtree []) ((catalogue 7).subtree [false,false])=true := by decide +kernel
theorem fastRect10_7_0000003 : shiftRectangle masks 10 7 ((catalogue 3).subtree []) (KeyTree.node .nil 41640171848065 .nil)=true := by decide +kernel
theorem fastRect10_7_0000004 : shiftRectangle masks 10 7 ((catalogue 3).subtree []) ((catalogue 7).subtree [false,true])=true := by decide +kernel
theorem fastRect10_7_0000005 : shiftRectangle masks 10 7 ((catalogue 3).subtree []) (KeyTree.node .nil 59587357971090 .nil)=true := by decide +kernel
theorem fastRect10_7_0000007 : shiftRectangle masks 10 7 ((catalogue 3).subtree []) ((catalogue 7).subtree [true,false])=true := by decide +kernel
theorem fastRect10_7_0000008 : shiftRectangle masks 10 7 ((catalogue 3).subtree []) (KeyTree.node .nil 78576936082288 .nil)=true := by decide +kernel
theorem fastRect10_7_0000009 : shiftRectangle masks 10 7 ((catalogue 3).subtree []) ((catalogue 7).subtree [true,true])=true := by decide +kernel
theorem fastRect10_8_0000003 : shiftRectangle masks 10 8 ((catalogue 2).subtree []) ((catalogue 8).subtree [false,false,false])=true := by decide +kernel
theorem fastRect10_8_0000004 : shiftRectangle masks 10 8 ((catalogue 2).subtree []) (KeyTree.node .nil 10990838874483627 .nil)=true := by decide +kernel
theorem fastRect10_8_0000005 : shiftRectangle masks 10 8 ((catalogue 2).subtree []) ((catalogue 8).subtree [false,false,true])=true := by decide +kernel
theorem fastRect10_8_0000006 : shiftRectangle masks 10 8 ((catalogue 2).subtree []) (KeyTree.node .nil 15314016504581820 .nil)=true := by decide +kernel
theorem fastRect10_8_0000008 : shiftRectangle masks 10 8 ((catalogue 2).subtree []) ((catalogue 8).subtree [false,true,false])=true := by decide +kernel
theorem fastRect10_8_0000009 : shiftRectangle masks 10 8 ((catalogue 2).subtree []) (KeyTree.node .nil 15868861375311719 .nil)=true := by decide +kernel
theorem fastRect10_8_0000010 : shiftRectangle masks 10 8 ((catalogue 2).subtree []) ((catalogue 8).subtree [false,true,true])=true := by decide +kernel

end
end ExactPath.IntervalExperiment.Kernel.Stage10
