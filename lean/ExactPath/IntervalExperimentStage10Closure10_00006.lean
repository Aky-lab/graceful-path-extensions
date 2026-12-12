import ExactPath.IntervalExperimentStage10Data
import ExactPath.IntervalExperimentBitsetTransforms

namespace ExactPath.IntervalExperiment.Kernel.Stage10
open Finite
noncomputable section
set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option Elab.async false

theorem fastRect10_9_0000086 : shiftRectangle masks 10 9 ((catalogue 1).subtree []) ((catalogue 9).subtree [true,true,true,false,false])=true := by decide +kernel
theorem fastRect10_9_0000087 : shiftRectangle masks 10 9 ((catalogue 1).subtree []) (KeyTree.node .nil 7721822138867702025 .nil)=true := by decide +kernel
theorem fastRect10_9_0000088 : shiftRectangle masks 10 9 ((catalogue 1).subtree []) ((catalogue 9).subtree [true,true,true,false,true])=true := by decide +kernel
theorem fastRect10_9_0000089 : shiftRectangle masks 10 9 ((catalogue 1).subtree []) (KeyTree.node .nil 7722130452321624619 .nil)=true := by decide +kernel
theorem fastRect10_9_0000091 : shiftRectangle masks 10 9 ((catalogue 1).subtree []) ((catalogue 9).subtree [true,true,true,true,false])=true := by decide +kernel
theorem fastRect10_9_0000092 : shiftRectangle masks 10 9 ((catalogue 1).subtree []) (KeyTree.node .nil 7726757598470923409 .nil)=true := by decide +kernel
theorem fastRect10_9_0000093 : shiftRectangle masks 10 9 ((catalogue 1).subtree []) ((catalogue 9).subtree [true,true,true,true,true])=true := by decide +kernel

end
end ExactPath.IntervalExperiment.Kernel.Stage10
