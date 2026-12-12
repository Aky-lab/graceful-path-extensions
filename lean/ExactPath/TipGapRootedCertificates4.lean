import ExactPath.TipGapRootedClosureData4

namespace ExactPath.TipGap.Finite
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option Elab.async false

theorem rootedGood4 : ∀ i, GoodParent (rootedCodes4 i) := by decide +kernel
theorem rootedMovesValid4 : ∀ i, (rootedMoves4 i).Valid (rootedCodes4 i) 0 := by decide +kernel
theorem rootedSequentialValid4 : ∀ i, (rootedSequential4 i).Valid (rootedCodes4 i) 0 ∧ (rootedSequential4 i).sequential = true := by decide +kernel

theorem rootedClosureValid4_0 : ∀ v,
  (rootedClosure4 0 v).2.Valid (appendParent (rootedCodes4 0) v)
    (rootedCodes5 (rootedClosure4 0 v).1) := by decide +kernel

theorem rootedClosureValid4_1 : ∀ v,
  (rootedClosure4 1 v).2.Valid (appendParent (rootedCodes4 1) v)
    (rootedCodes5 (rootedClosure4 1 v).1) := by decide +kernel

theorem rootedClosureValid4_2 : ∀ v,
  (rootedClosure4 2 v).2.Valid (appendParent (rootedCodes4 2) v)
    (rootedCodes5 (rootedClosure4 2 v).1) := by decide +kernel

theorem rootedClosureValid4_3 : ∀ v,
  (rootedClosure4 3 v).2.Valid (appendParent (rootedCodes4 3) v)
    (rootedCodes5 (rootedClosure4 3 v).1) := by decide +kernel

theorem rootedClosureValid4_4 : ∀ v,
  (rootedClosure4 4 v).2.Valid (appendParent (rootedCodes4 4) v)
    (rootedCodes5 (rootedClosure4 4 v).1) := by decide +kernel

theorem rootedClosureValid4_5 : ∀ v,
  (rootedClosure4 5 v).2.Valid (appendParent (rootedCodes4 5) v)
    (rootedCodes5 (rootedClosure4 5 v).1) := by decide +kernel

theorem rootedClosureValid4_6 : ∀ v,
  (rootedClosure4 6 v).2.Valid (appendParent (rootedCodes4 6) v)
    (rootedCodes5 (rootedClosure4 6 v).1) := by decide +kernel

theorem rootedClosureValid4_7 : ∀ v,
  (rootedClosure4 7 v).2.Valid (appendParent (rootedCodes4 7) v)
    (rootedCodes5 (rootedClosure4 7 v).1) := by decide +kernel

theorem rootedClosureValid4_8 : ∀ v,
  (rootedClosure4 8 v).2.Valid (appendParent (rootedCodes4 8) v)
    (rootedCodes5 (rootedClosure4 8 v).1) := by decide +kernel

theorem rootedClosureValid4 : ∀ i v,
  (rootedClosure4 i v).2.Valid (appendParent (rootedCodes4 i) v)
    (rootedCodes5 (rootedClosure4 i v).1) := by
  intro i
  fin_cases i
  · exact rootedClosureValid4_0
  · exact rootedClosureValid4_1
  · exact rootedClosureValid4_2
  · exact rootedClosureValid4_3
  · exact rootedClosureValid4_4
  · exact rootedClosureValid4_5
  · exact rootedClosureValid4_6
  · exact rootedClosureValid4_7
  · exact rootedClosureValid4_8

end ExactPath.TipGap.Finite
