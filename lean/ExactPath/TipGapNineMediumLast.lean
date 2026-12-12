import ExactPath.TipGapNineFastCheck

namespace ExactPath.TipGap.Finite
set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option Elab.async false

/-- A210-candidate diagnostic at the final base slice, exercising the worst
traversal position as well as the lightweight graph predicate. -/
theorem nineMediumLast : nineInsertionFast 0 1 2
    ((([3,4,5,6,7,8] : List (Fin 9)).permutations'.drop 690).take 30)=[] := by
  decide +kernel

end ExactPath.TipGap.Finite
