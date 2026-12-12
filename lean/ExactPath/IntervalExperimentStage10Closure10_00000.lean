import ExactPath.IntervalExperimentStage10Data
import ExactPath.IntervalExperimentBitsetTransforms

namespace ExactPath.IntervalExperiment.Kernel.Stage10
open Finite
noncomputable section
set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option Elab.async false

theorem fastRect10_1_0000008 : shiftRectangle masks 10 1 ((catalogue 9).subtree [false,false,false,false,false,false,false,false]) ((catalogue 1).subtree [])=true := by decide +kernel
theorem fastRect10_1_0000009 : shiftRectangle masks 10 1 (KeyTree.node .nil 1560858427653732959 .nil) ((catalogue 1).subtree [])=true := by decide +kernel
theorem fastRect10_1_0000010 : shiftRectangle masks 10 1 ((catalogue 9).subtree [false,false,false,false,false,false,false,true]) ((catalogue 1).subtree [])=true := by decide +kernel
theorem fastRect10_1_0000011 : shiftRectangle masks 10 1 (KeyTree.node .nil 1783879732689657746 .nil) ((catalogue 1).subtree [])=true := by decide +kernel
theorem fastRect10_1_0000012 : shiftRectangle masks 10 1 ((catalogue 9).subtree [false,false,false,false,false,false,true]) ((catalogue 1).subtree [])=true := by decide +kernel
theorem fastRect10_1_0000013 : shiftRectangle masks 10 1 (KeyTree.node .nil 2672493646880471681 .nil) ((catalogue 1).subtree [])=true := by decide +kernel
theorem fastRect10_1_0000016 : shiftRectangle masks 10 1 ((catalogue 9).subtree [false,false,false,false,false,true,false,false]) ((catalogue 1).subtree [])=true := by decide +kernel
theorem fastRect10_1_0000017 : shiftRectangle masks 10 1 (KeyTree.node .nil 2673072171751758755 .nil) ((catalogue 1).subtree [])=true := by decide +kernel
theorem fastRect10_1_0000018 : shiftRectangle masks 10 1 ((catalogue 9).subtree [false,false,false,false,false,true,false,true]) ((catalogue 1).subtree [])=true := by decide +kernel
theorem fastRect10_1_0000019 : shiftRectangle masks 10 1 (KeyTree.node .nil 2750289411388118145 .nil) ((catalogue 1).subtree [])=true := by decide +kernel
theorem fastRect10_1_0000020 : shiftRectangle masks 10 1 ((catalogue 9).subtree [false,false,false,false,false,true,true]) ((catalogue 1).subtree [])=true := by decide +kernel
theorem fastRect10_1_0000021 : shiftRectangle masks 10 1 (KeyTree.node .nil 2750292836165952692 .nil) ((catalogue 1).subtree [])=true := by decide +kernel
theorem fastRect10_1_0000024 : shiftRectangle masks 10 1 ((catalogue 9).subtree [false,false,false,false,true,false,false]) ((catalogue 1).subtree [])=true := by decide +kernel
theorem fastRect10_1_0000025 : shiftRectangle masks 10 1 (KeyTree.node .nil 2824645586362913972 .nil) ((catalogue 1).subtree [])=true := by decide +kernel
theorem fastRect10_1_0000026 : shiftRectangle masks 10 1 ((catalogue 9).subtree [false,false,false,false,true,false,true]) ((catalogue 1).subtree [])=true := by decide +kernel
theorem fastRect10_1_0000027 : shiftRectangle masks 10 1 (KeyTree.node .nil 2898391778455377042 .nil) ((catalogue 1).subtree [])=true := by decide +kernel
theorem fastRect10_1_0000029 : shiftRectangle masks 10 1 ((catalogue 9).subtree [false,false,false,false,true,true,false]) ((catalogue 1).subtree [])=true := by decide +kernel
theorem fastRect10_1_0000030 : shiftRectangle masks 10 1 (KeyTree.node .nil 2968409022681679745 .nil) ((catalogue 1).subtree [])=true := by decide +kernel
theorem fastRect10_1_0000031 : shiftRectangle masks 10 1 ((catalogue 9).subtree [false,false,false,false,true,true,true]) ((catalogue 1).subtree [])=true := by decide +kernel
theorem fastRect10_1_0000032 : shiftRectangle masks 10 1 (KeyTree.node .nil 2973326482664061927 .nil) ((catalogue 1).subtree [])=true := by decide +kernel
theorem fastRect10_1_0000036 : shiftRectangle masks 10 1 ((catalogue 9).subtree [false,false,false,true,false,false,false]) ((catalogue 1).subtree [])=true := by decide +kernel
theorem fastRect10_1_0000037 : shiftRectangle masks 10 1 (KeyTree.node .nil 3931652621241220498 .nil) ((catalogue 1).subtree [])=true := by decide +kernel
theorem fastRect10_1_0000038 : shiftRectangle masks 10 1 ((catalogue 9).subtree [false,false,false,true,false,false,true]) ((catalogue 1).subtree [])=true := by decide +kernel
theorem fastRect10_1_0000039 : shiftRectangle masks 10 1 (KeyTree.node .nil 3935397274221561251 .nil) ((catalogue 1).subtree [])=true := by decide +kernel
theorem fastRect10_1_0000042 : shiftRectangle masks 10 1 ((catalogue 9).subtree [false,false,false,true,false,true,false,false]) ((catalogue 1).subtree [])=true := by decide +kernel
theorem fastRect10_1_0000043 : shiftRectangle masks 10 1 (KeyTree.node .nil 3935399525477817029 .nil) ((catalogue 1).subtree [])=true := by decide +kernel
theorem fastRect10_1_0000044 : shiftRectangle masks 10 1 ((catalogue 9).subtree [false,false,false,true,false,true,false,true]) ((catalogue 1).subtree [])=true := by decide +kernel
theorem fastRect10_1_0000045 : shiftRectangle masks 10 1 (KeyTree.node .nil 3935686479817283986 .nil) ((catalogue 1).subtree [])=true := by decide +kernel
theorem fastRect10_1_0000046 : shiftRectangle masks 10 1 ((catalogue 9).subtree [false,false,false,true,false,true,true]) ((catalogue 1).subtree [])=true := by decide +kernel
theorem fastRect10_1_0000047 : shiftRectangle masks 10 1 (KeyTree.node .nil 3935702237077413556 .nil) ((catalogue 1).subtree [])=true := by decide +kernel
theorem fastRect10_1_0000051 : shiftRectangle masks 10 1 ((catalogue 9).subtree [false,false,false,true,true,false,false,false]) ((catalogue 1).subtree [])=true := by decide +kernel
theorem fastRect10_1_0000052 : shiftRectangle masks 10 1 (KeyTree.node .nil 3935702246057964502 .nil) ((catalogue 1).subtree [])=true := by decide +kernel
theorem fastRect10_1_0000053 : shiftRectangle masks 10 1 ((catalogue 9).subtree [false,false,false,true,true,false,false,true]) ((catalogue 1).subtree [])=true := by decide +kernel
theorem fastRect10_1_0000054 : shiftRectangle masks 10 1 (KeyTree.node .nil 3935991499589079493 .nil) ((catalogue 1).subtree [])=true := by decide +kernel
theorem fastRect10_1_0000055 : shiftRectangle masks 10 1 ((catalogue 9).subtree [false,false,false,true,true,false,true]) ((catalogue 1).subtree [])=true := by decide +kernel
theorem fastRect10_1_0000056 : shiftRectangle masks 10 1 (KeyTree.node .nil 3935991556387058663 .nil) ((catalogue 1).subtree [])=true := by decide +kernel
theorem fastRect10_1_0000058 : shiftRectangle masks 10 1 ((catalogue 9).subtree [false,false,false,true,true,true,false]) ((catalogue 1).subtree [])=true := by decide +kernel
theorem fastRect10_1_0000059 : shiftRectangle masks 10 1 (KeyTree.node .nil 3936280818915632888 .nil) ((catalogue 1).subtree [])=true := by decide +kernel
theorem fastRect10_1_0000060 : shiftRectangle masks 10 1 ((catalogue 9).subtree [false,false,false,true,true,true,true]) ((catalogue 1).subtree [])=true := by decide +kernel
theorem fastRect10_1_0000061 : shiftRectangle masks 10 1 (KeyTree.node .nil 4009159123423988626 .nil) ((catalogue 1).subtree [])=true := by decide +kernel
theorem fastRect10_1_0000066 : shiftRectangle masks 10 1 ((catalogue 9).subtree [false,false,true,false,false,false,false]) ((catalogue 1).subtree [])=true := by decide +kernel
theorem fastRect10_1_0000067 : shiftRectangle masks 10 1 (KeyTree.node .nil 4010023577488280483 .nil) ((catalogue 1).subtree [])=true := by decide +kernel
theorem fastRect10_1_0000068 : shiftRectangle masks 10 1 ((catalogue 9).subtree [false,false,true,false,false,false,true]) ((catalogue 1).subtree [])=true := by decide +kernel
theorem fastRect10_1_0000069 : shiftRectangle masks 10 1 (KeyTree.node .nil 4014076569876563141 .nil) ((catalogue 1).subtree [])=true := by decide +kernel
theorem fastRect10_1_0000071 : shiftRectangle masks 10 1 ((catalogue 9).subtree [false,false,true,false,false,true,false]) ((catalogue 1).subtree [])=true := by decide +kernel
theorem fastRect10_1_0000072 : shiftRectangle masks 10 1 (KeyTree.node .nil 4014077695631637206 .nil) ((catalogue 1).subtree [])=true := by decide +kernel
theorem fastRect10_1_0000073 : shiftRectangle masks 10 1 ((catalogue 9).subtree [false,false,true,false,false,true,true]) ((catalogue 1).subtree [])=true := by decide +kernel
theorem fastRect10_1_0000074 : shiftRectangle masks 10 1 (KeyTree.node .nil 4014077756741163000 .nil) ((catalogue 1).subtree [])=true := by decide +kernel
theorem fastRect10_1_0000077 : shiftRectangle masks 10 1 ((catalogue 9).subtree [false,false,true,false,true,false,false]) ((catalogue 1).subtree [])=true := by decide +kernel
theorem fastRect10_1_0000078 : shiftRectangle masks 10 1 (KeyTree.node .nil 4014078882479196169 .nil) ((catalogue 1).subtree [])=true := by decide +kernel
theorem fastRect10_1_0000079 : shiftRectangle masks 10 1 ((catalogue 9).subtree [false,false,true,false,true,false,true]) ((catalogue 1).subtree [])=true := by decide +kernel
theorem fastRect10_1_0000080 : shiftRectangle masks 10 1 (KeyTree.node .nil 4078597851725473921 .nil) ((catalogue 1).subtree [])=true := by decide +kernel
theorem fastRect10_1_0000082 : shiftRectangle masks 10 1 ((catalogue 9).subtree [false,false,true,false,true,true,false]) ((catalogue 1).subtree [])=true := by decide +kernel
theorem fastRect10_1_0000083 : shiftRectangle masks 10 1 (KeyTree.node .nil 4083515298398784453 .nil) ((catalogue 1).subtree [])=true := by decide +kernel
theorem fastRect10_1_0000084 : shiftRectangle masks 10 1 ((catalogue 9).subtree [false,false,true,false,true,true,true]) ((catalogue 1).subtree [])=true := by decide +kernel
theorem fastRect10_1_0000085 : shiftRectangle masks 10 1 (KeyTree.node .nil 4084668966783740101 .nil) ((catalogue 1).subtree [])=true := by decide +kernel
theorem fastRect10_1_0000090 : shiftRectangle masks 10 1 ((catalogue 9).subtree [false,false,true,true,false,false,false,false]) ((catalogue 1).subtree [])=true := by decide +kernel
theorem fastRect10_1_0000091 : shiftRectangle masks 10 1 (KeyTree.node .nil 4088432753576233464 .nil) ((catalogue 1).subtree [])=true := by decide +kernel
theorem fastRect10_1_0000092 : shiftRectangle masks 10 1 ((catalogue 9).subtree [false,false,true,true,false,false,false,true]) ((catalogue 1).subtree [])=true := by decide +kernel
theorem fastRect10_1_0000093 : shiftRectangle masks 10 1 (KeyTree.node .nil 4088432753611173641 .nil) ((catalogue 1).subtree [])=true := by decide +kernel
theorem fastRect10_1_0000094 : shiftRectangle masks 10 1 ((catalogue 9).subtree [false,false,true,true,false,false,true]) ((catalogue 1).subtree [])=true := by decide +kernel
theorem fastRect10_1_0000095 : shiftRectangle masks 10 1 (KeyTree.node .nil 4088432762590799386 .nil) ((catalogue 1).subtree [])=true := by decide +kernel
theorem fastRect10_1_0000097 : shiftRectangle masks 10 1 ((catalogue 9).subtree [false,false,true,true,false,true,false]) ((catalogue 1).subtree [])=true := by decide +kernel
theorem fastRect10_1_0000098 : shiftRectangle masks 10 1 (KeyTree.node .nil 4157855715841791173 .nil) ((catalogue 1).subtree [])=true := by decide +kernel

end
end ExactPath.IntervalExperiment.Kernel.Stage10
