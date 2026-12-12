import ExactPath.TipGapRootedClosureData3

namespace ExactPath.TipGap.Finite
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option Elab.async false

theorem rootedGood3 : ∀ i, GoodParent (rootedCodes3 i) := by decide +kernel
theorem rootedMovesValid3 : ∀ i, (rootedMoves3 i).Valid (rootedCodes3 i) 0 := by decide +kernel
theorem rootedSequentialValid3 : ∀ i, (rootedSequential3 i).Valid (rootedCodes3 i) 0 ∧ (rootedSequential3 i).sequential = true := by decide +kernel

theorem rootedClosureValid3_0 : ∀ v,
  (rootedClosure3 0 v).2.Valid (appendParent (rootedCodes3 0) v)
    (rootedCodes4 (rootedClosure3 0 v).1) := by decide +kernel

theorem rootedClosureValid3_1 : ∀ v,
  (rootedClosure3 1 v).2.Valid (appendParent (rootedCodes3 1) v)
    (rootedCodes4 (rootedClosure3 1 v).1) := by decide +kernel

theorem rootedClosureValid3_2 : ∀ v,
  (rootedClosure3 2 v).2.Valid (appendParent (rootedCodes3 2) v)
    (rootedCodes4 (rootedClosure3 2 v).1) := by decide +kernel

theorem rootedClosureValid3_3 : ∀ v,
  (rootedClosure3 3 v).2.Valid (appendParent (rootedCodes3 3) v)
    (rootedCodes4 (rootedClosure3 3 v).1) := by decide +kernel

theorem rootedClosureValid3 : ∀ i v,
  (rootedClosure3 i v).2.Valid (appendParent (rootedCodes3 i) v)
    (rootedCodes4 (rootedClosure3 i v).1) := by
  intro i
  fin_cases i
  · exact rootedClosureValid3_0
  · exact rootedClosureValid3_1
  · exact rootedClosureValid3_2
  · exact rootedClosureValid3_3

end ExactPath.TipGap.Finite
