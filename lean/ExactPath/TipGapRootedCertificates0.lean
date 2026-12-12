import ExactPath.TipGapRootedClosureData0

namespace ExactPath.TipGap.Finite
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option Elab.async false

theorem rootedGood0 : ∀ i, GoodParent (rootedCodes0 i) := by decide +kernel
theorem rootedMovesValid0 : ∀ i, (rootedMoves0 i).Valid (rootedCodes0 i) 0 := by decide +kernel
theorem rootedSequentialValid0 : ∀ i, (rootedSequential0 i).Valid (rootedCodes0 i) 0 ∧ (rootedSequential0 i).sequential = true := by decide +kernel

theorem rootedClosureValid0_0 : ∀ v,
  (rootedClosure0 0 v).2.Valid (appendParent (rootedCodes0 0) v)
    (rootedCodes1 (rootedClosure0 0 v).1) := by decide +kernel

theorem rootedClosureValid0 : ∀ i v,
  (rootedClosure0 i v).2.Valid (appendParent (rootedCodes0 i) v)
    (rootedCodes1 (rootedClosure0 i v).1) := by
  intro i
  fin_cases i
  · exact rootedClosureValid0_0

end ExactPath.TipGap.Finite
