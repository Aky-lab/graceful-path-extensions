import ExactPath.TipGapRootedClosureData2

namespace ExactPath.TipGap.Finite
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option Elab.async false

theorem rootedGood2 : ∀ i, GoodParent (rootedCodes2 i) := by decide +kernel
theorem rootedMovesValid2 : ∀ i, (rootedMoves2 i).Valid (rootedCodes2 i) 0 := by decide +kernel
theorem rootedSequentialValid2 : ∀ i, (rootedSequential2 i).Valid (rootedCodes2 i) 0 ∧ (rootedSequential2 i).sequential = true := by decide +kernel

theorem rootedClosureValid2_0 : ∀ v,
  (rootedClosure2 0 v).2.Valid (appendParent (rootedCodes2 0) v)
    (rootedCodes3 (rootedClosure2 0 v).1) := by decide +kernel

theorem rootedClosureValid2_1 : ∀ v,
  (rootedClosure2 1 v).2.Valid (appendParent (rootedCodes2 1) v)
    (rootedCodes3 (rootedClosure2 1 v).1) := by decide +kernel

theorem rootedClosureValid2 : ∀ i v,
  (rootedClosure2 i v).2.Valid (appendParent (rootedCodes2 i) v)
    (rootedCodes3 (rootedClosure2 i v).1) := by
  intro i
  fin_cases i
  · exact rootedClosureValid2_0
  · exact rootedClosureValid2_1

end ExactPath.TipGap.Finite
