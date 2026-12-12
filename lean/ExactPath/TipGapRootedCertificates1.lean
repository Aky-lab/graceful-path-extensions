import ExactPath.TipGapRootedClosureData1

namespace ExactPath.TipGap.Finite
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option Elab.async false

theorem rootedGood1 : ∀ i, GoodParent (rootedCodes1 i) := by decide +kernel
theorem rootedMovesValid1 : ∀ i, (rootedMoves1 i).Valid (rootedCodes1 i) 0 := by decide +kernel
theorem rootedSequentialValid1 : ∀ i, (rootedSequential1 i).Valid (rootedCodes1 i) 0 ∧ (rootedSequential1 i).sequential = true := by decide +kernel

theorem rootedClosureValid1_0 : ∀ v,
  (rootedClosure1 0 v).2.Valid (appendParent (rootedCodes1 0) v)
    (rootedCodes2 (rootedClosure1 0 v).1) := by decide +kernel

theorem rootedClosureValid1 : ∀ i v,
  (rootedClosure1 i v).2.Valid (appendParent (rootedCodes1 i) v)
    (rootedCodes2 (rootedClosure1 i v).1) := by
  intro i
  fin_cases i
  · exact rootedClosureValid1_0

end ExactPath.TipGap.Finite
