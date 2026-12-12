import ExactPath.IntervalExperimentStage10Data
import ExactPath.IntervalExperimentBitsetTransforms

namespace ExactPath.IntervalExperiment.Kernel.Stage10
open Finite
noncomputable section
set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option Elab.async false

theorem fastRect10_8_0000011 : shiftRectangle masks 10 8 ((catalogue 2).subtree []) (KeyTree.node .nil 20211164347373483 .nil)=true := by decide +kernel
theorem fastRect10_8_0000014 : shiftRectangle masks 10 8 ((catalogue 2).subtree []) ((catalogue 8).subtree [true,false,false])=true := by decide +kernel
theorem fastRect10_8_0000015 : shiftRectangle masks 10 8 ((catalogue 2).subtree []) (KeyTree.node .nil 20231476282145536 .nil)=true := by decide +kernel
theorem fastRect10_8_0000016 : shiftRectangle masks 10 8 ((catalogue 2).subtree []) ((catalogue 8).subtree [true,false,true])=true := by decide +kernel
theorem fastRect10_8_0000017 : shiftRectangle masks 10 8 ((catalogue 2).subtree []) (KeyTree.node .nil 20536364720390878 .nil)=true := by decide +kernel
theorem fastRect10_8_0000019 : shiftRectangle masks 10 8 ((catalogue 2).subtree []) ((catalogue 8).subtree [true,true,false])=true := by decide +kernel
theorem fastRect10_8_0000020 : shiftRectangle masks 10 8 ((catalogue 2).subtree []) (KeyTree.node .nil 25128610799881950 .nil)=true := by decide +kernel
theorem fastRect10_8_0000021 : shiftRectangle masks 10 8 ((catalogue 2).subtree []) ((catalogue 8).subtree [true,true,true])=true := by decide +kernel
theorem fastRect10_9_0000005 : shiftRectangle masks 10 9 ((catalogue 1).subtree []) ((catalogue 9).subtree [false,false,false,false,false])=true := by decide +kernel
theorem fastRect10_9_0000006 : shiftRectangle masks 10 9 ((catalogue 1).subtree []) (KeyTree.node .nil 2750292836165952692 .nil)=true := by decide +kernel
theorem fastRect10_9_0000007 : shiftRectangle masks 10 9 ((catalogue 1).subtree []) ((catalogue 9).subtree [false,false,false,false,true])=true := by decide +kernel
theorem fastRect10_9_0000008 : shiftRectangle masks 10 9 ((catalogue 1).subtree []) (KeyTree.node .nil 2973326482664061927 .nil)=true := by decide +kernel
theorem fastRect10_9_0000010 : shiftRectangle masks 10 9 ((catalogue 1).subtree []) ((catalogue 9).subtree [false,false,false,true,false])=true := by decide +kernel
theorem fastRect10_9_0000011 : shiftRectangle masks 10 9 ((catalogue 1).subtree []) (KeyTree.node .nil 3935702237077413556 .nil)=true := by decide +kernel
theorem fastRect10_9_0000012 : shiftRectangle masks 10 9 ((catalogue 1).subtree []) ((catalogue 9).subtree [false,false,false,true,true])=true := by decide +kernel
theorem fastRect10_9_0000013 : shiftRectangle masks 10 9 ((catalogue 1).subtree []) (KeyTree.node .nil 4009159123423988626 .nil)=true := by decide +kernel
theorem fastRect10_9_0000016 : shiftRectangle masks 10 9 ((catalogue 1).subtree []) ((catalogue 9).subtree [false,false,true,false,false])=true := by decide +kernel
theorem fastRect10_9_0000017 : shiftRectangle masks 10 9 ((catalogue 1).subtree []) (KeyTree.node .nil 4014077756741163000 .nil)=true := by decide +kernel
theorem fastRect10_9_0000018 : shiftRectangle masks 10 9 ((catalogue 1).subtree []) ((catalogue 9).subtree [false,false,true,false,true])=true := by decide +kernel
theorem fastRect10_9_0000019 : shiftRectangle masks 10 9 ((catalogue 1).subtree []) (KeyTree.node .nil 4084668966783740101 .nil)=true := by decide +kernel
theorem fastRect10_9_0000021 : shiftRectangle masks 10 9 ((catalogue 1).subtree []) ((catalogue 9).subtree [false,false,true,true,false])=true := by decide +kernel
theorem fastRect10_9_0000022 : shiftRectangle masks 10 9 ((catalogue 1).subtree []) (KeyTree.node .nil 4158721308561715158 .nil)=true := by decide +kernel
theorem fastRect10_9_0000023 : shiftRectangle masks 10 9 ((catalogue 1).subtree []) ((catalogue 9).subtree [false,false,true,true,true])=true := by decide +kernel
theorem fastRect10_9_0000024 : shiftRectangle masks 10 9 ((catalogue 1).subtree []) (KeyTree.node .nil 5194268055045638819 .nil)=true := by decide +kernel
theorem fastRect10_9_0000028 : shiftRectangle masks 10 9 ((catalogue 1).subtree []) ((catalogue 9).subtree [false,true,false,false,false])=true := by decide +kernel
theorem fastRect10_9_0000029 : shiftRectangle masks 10 9 ((catalogue 1).subtree []) (KeyTree.node .nil 5199183259188427478 .nil)=true := by decide +kernel
theorem fastRect10_9_0000030 : shiftRectangle masks 10 9 ((catalogue 1).subtree []) ((catalogue 9).subtree [false,true,false,false,true])=true := by decide +kernel
theorem fastRect10_9_0000031 : shiftRectangle masks 10 9 ((catalogue 1).subtree []) (KeyTree.node .nil 5199454517580920500 .nil)=true := by decide +kernel
theorem fastRect10_9_0000033 : shiftRectangle masks 10 9 ((catalogue 1).subtree []) ((catalogue 9).subtree [false,true,false,true,false])=true := by decide +kernel
theorem fastRect10_9_0000034 : shiftRectangle masks 10 9 ((catalogue 1).subtree []) (KeyTree.node .nil 5199489408908879642 .nil)=true := by decide +kernel
theorem fastRect10_9_0000035 : shiftRectangle masks 10 9 ((catalogue 1).subtree []) ((catalogue 9).subtree [false,true,false,true,true])=true := by decide +kernel
theorem fastRect10_9_0000036 : shiftRectangle masks 10 9 ((catalogue 1).subtree []) (KeyTree.node .nil 5269182503844814243 .nil)=true := by decide +kernel
theorem fastRect10_9_0000039 : shiftRectangle masks 10 9 ((catalogue 1).subtree []) ((catalogue 9).subtree [false,true,true,false,false])=true := by decide +kernel
theorem fastRect10_9_0000040 : shiftRectangle masks 10 9 ((catalogue 1).subtree []) (KeyTree.node .nil 5273524793644592871 .nil)=true := by decide +kernel
theorem fastRect10_9_0000041 : shiftRectangle masks 10 9 ((catalogue 1).subtree []) ((catalogue 9).subtree [false,true,true,false,true])=true := by decide +kernel
theorem fastRect10_9_0000042 : shiftRectangle masks 10 9 ((catalogue 1).subtree []) (KeyTree.node .nil 5277848045539394330 .nil)=true := by decide +kernel
theorem fastRect10_9_0000044 : shiftRectangle masks 10 9 ((catalogue 1).subtree []) ((catalogue 9).subtree [false,true,true,true,false])=true := by decide +kernel
theorem fastRect10_9_0000045 : shiftRectangle masks 10 9 ((catalogue 1).subtree []) (KeyTree.node .nil 5342082294217109957 .nil)=true := by decide +kernel
theorem fastRect10_9_0000046 : shiftRectangle masks 10 9 ((catalogue 1).subtree []) ((catalogue 9).subtree [false,true,true,true,true])=true := by decide +kernel
theorem fastRect10_9_0000047 : shiftRectangle masks 10 9 ((catalogue 1).subtree []) (KeyTree.node .nil 5347829272903465379 .nil)=true := by decide +kernel
theorem fastRect10_9_0000052 : shiftRectangle masks 10 9 ((catalogue 1).subtree []) ((catalogue 9).subtree [true,false,false,false,false])=true := by decide +kernel
theorem fastRect10_9_0000053 : shiftRectangle masks 10 9 ((catalogue 1).subtree []) (KeyTree.node .nil 5416724306552956357 .nil)=true := by decide +kernel
theorem fastRect10_9_0000054 : shiftRectangle masks 10 9 ((catalogue 1).subtree []) ((catalogue 9).subtree [true,false,false,false,true])=true := by decide +kernel
theorem fastRect10_9_0000055 : shiftRectangle masks 10 9 ((catalogue 1).subtree []) (KeyTree.node .nil 6453425951893240517 .nil)=true := by decide +kernel
theorem fastRect10_9_0000057 : shiftRectangle masks 10 9 ((catalogue 1).subtree []) ((catalogue 9).subtree [true,false,false,true,false])=true := by decide +kernel
theorem fastRect10_9_0000058 : shiftRectangle masks 10 9 ((catalogue 1).subtree []) (KeyTree.node .nil 6458325350771617989 .nil)=true := by decide +kernel
theorem fastRect10_9_0000059 : shiftRectangle masks 10 9 ((catalogue 1).subtree []) ((catalogue 9).subtree [true,false,false,true,true])=true := by decide +kernel
theorem fastRect10_9_0000060 : shiftRectangle masks 10 9 ((catalogue 1).subtree []) (KeyTree.node .nil 6462952422469427192 .nil)=true := by decide +kernel
theorem fastRect10_9_0000063 : shiftRectangle masks 10 9 ((catalogue 1).subtree []) ((catalogue 9).subtree [true,false,true,false,false])=true := by decide +kernel
theorem fastRect10_9_0000064 : shiftRectangle masks 10 9 ((catalogue 1).subtree []) (KeyTree.node .nil 6462971552173795371 .nil)=true := by decide +kernel
theorem fastRect10_9_0000065 : shiftRectangle masks 10 9 ((catalogue 1).subtree []) ((catalogue 9).subtree [true,false,true,false,true])=true := by decide +kernel
theorem fastRect10_9_0000066 : shiftRectangle masks 10 9 ((catalogue 1).subtree []) (KeyTree.node .nil 6463260744427421961 .nil)=true := by decide +kernel
theorem fastRect10_9_0000068 : shiftRectangle masks 10 9 ((catalogue 1).subtree []) ((catalogue 9).subtree [true,false,true,true,false])=true := by decide +kernel
theorem fastRect10_9_0000069 : shiftRectangle masks 10 9 ((catalogue 1).subtree []) (KeyTree.node .nil 6528341517484838341 .nil)=true := by decide +kernel
theorem fastRect10_9_0000070 : shiftRectangle masks 10 9 ((catalogue 1).subtree []) ((catalogue 9).subtree [true,false,true,true,true])=true := by decide +kernel
theorem fastRect10_9_0000071 : shiftRectangle masks 10 9 ((catalogue 1).subtree []) (KeyTree.node .nil 6532699595405480781 .nil)=true := by decide +kernel
theorem fastRect10_9_0000075 : shiftRectangle masks 10 9 ((catalogue 1).subtree []) ((catalogue 9).subtree [true,true,false,false,false])=true := by decide +kernel
theorem fastRect10_9_0000076 : shiftRectangle masks 10 9 ((catalogue 1).subtree []) (KeyTree.node .nil 6537307485286855245 .nil)=true := by decide +kernel
theorem fastRect10_9_0000077 : shiftRectangle masks 10 9 ((catalogue 1).subtree []) ((catalogue 9).subtree [true,true,false,false,true])=true := by decide +kernel
theorem fastRect10_9_0000078 : shiftRectangle masks 10 9 ((catalogue 1).subtree []) (KeyTree.node .nil 6541631779471665741 .nil)=true := by decide +kernel
theorem fastRect10_9_0000080 : shiftRectangle masks 10 9 ((catalogue 1).subtree []) ((catalogue 9).subtree [true,true,false,true,false])=true := by decide +kernel
theorem fastRect10_9_0000081 : shiftRectangle masks 10 9 ((catalogue 1).subtree []) (KeyTree.node .nil 6606998337675293637 .nil)=true := by decide +kernel
theorem fastRect10_9_0000082 : shiftRectangle masks 10 9 ((catalogue 1).subtree []) ((catalogue 9).subtree [true,true,false,true,true])=true := by decide +kernel
theorem fastRect10_9_0000083 : shiftRectangle masks 10 9 ((catalogue 1).subtree []) (KeyTree.node .nil 7712874188783357432 .nil)=true := by decide +kernel

end
end ExactPath.IntervalExperiment.Kernel.Stage10
