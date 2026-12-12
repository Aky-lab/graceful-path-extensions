import ExactPath.TipGapRootedClosureData5

namespace ExactPath.TipGap.Finite
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option Elab.async false

theorem rootedGood5 : ∀ i, GoodParent (rootedCodes5 i) := by decide +kernel
theorem rootedMovesValid5 : ∀ i, (rootedMoves5 i).Valid (rootedCodes5 i) 0 := by decide +kernel

theorem rootedClosureValid5_0 : ∀ v,
  (rootedClosure5 0 v).2.Valid (appendParent (rootedCodes5 0) v)
    (rootedCodes6 (rootedClosure5 0 v).1) := by decide +kernel

theorem rootedClosureValid5_1 : ∀ v,
  (rootedClosure5 1 v).2.Valid (appendParent (rootedCodes5 1) v)
    (rootedCodes6 (rootedClosure5 1 v).1) := by decide +kernel

theorem rootedClosureValid5_2 : ∀ v,
  (rootedClosure5 2 v).2.Valid (appendParent (rootedCodes5 2) v)
    (rootedCodes6 (rootedClosure5 2 v).1) := by decide +kernel

theorem rootedClosureValid5_3 : ∀ v,
  (rootedClosure5 3 v).2.Valid (appendParent (rootedCodes5 3) v)
    (rootedCodes6 (rootedClosure5 3 v).1) := by decide +kernel

theorem rootedClosureValid5_4 : ∀ v,
  (rootedClosure5 4 v).2.Valid (appendParent (rootedCodes5 4) v)
    (rootedCodes6 (rootedClosure5 4 v).1) := by decide +kernel

theorem rootedClosureValid5_5 : ∀ v,
  (rootedClosure5 5 v).2.Valid (appendParent (rootedCodes5 5) v)
    (rootedCodes6 (rootedClosure5 5 v).1) := by decide +kernel

theorem rootedClosureValid5_6 : ∀ v,
  (rootedClosure5 6 v).2.Valid (appendParent (rootedCodes5 6) v)
    (rootedCodes6 (rootedClosure5 6 v).1) := by decide +kernel

theorem rootedClosureValid5_7 : ∀ v,
  (rootedClosure5 7 v).2.Valid (appendParent (rootedCodes5 7) v)
    (rootedCodes6 (rootedClosure5 7 v).1) := by decide +kernel

theorem rootedClosureValid5_8 : ∀ v,
  (rootedClosure5 8 v).2.Valid (appendParent (rootedCodes5 8) v)
    (rootedCodes6 (rootedClosure5 8 v).1) := by decide +kernel

theorem rootedClosureValid5_9 : ∀ v,
  (rootedClosure5 9 v).2.Valid (appendParent (rootedCodes5 9) v)
    (rootedCodes6 (rootedClosure5 9 v).1) := by decide +kernel

theorem rootedClosureValid5_10 : ∀ v,
  (rootedClosure5 10 v).2.Valid (appendParent (rootedCodes5 10) v)
    (rootedCodes6 (rootedClosure5 10 v).1) := by decide +kernel

theorem rootedClosureValid5_11 : ∀ v,
  (rootedClosure5 11 v).2.Valid (appendParent (rootedCodes5 11) v)
    (rootedCodes6 (rootedClosure5 11 v).1) := by decide +kernel

theorem rootedClosureValid5_12 : ∀ v,
  (rootedClosure5 12 v).2.Valid (appendParent (rootedCodes5 12) v)
    (rootedCodes6 (rootedClosure5 12 v).1) := by decide +kernel

theorem rootedClosureValid5_13 : ∀ v,
  (rootedClosure5 13 v).2.Valid (appendParent (rootedCodes5 13) v)
    (rootedCodes6 (rootedClosure5 13 v).1) := by decide +kernel

theorem rootedClosureValid5_14 : ∀ v,
  (rootedClosure5 14 v).2.Valid (appendParent (rootedCodes5 14) v)
    (rootedCodes6 (rootedClosure5 14 v).1) := by decide +kernel

theorem rootedClosureValid5_15 : ∀ v,
  (rootedClosure5 15 v).2.Valid (appendParent (rootedCodes5 15) v)
    (rootedCodes6 (rootedClosure5 15 v).1) := by decide +kernel

theorem rootedClosureValid5_16 : ∀ v,
  (rootedClosure5 16 v).2.Valid (appendParent (rootedCodes5 16) v)
    (rootedCodes6 (rootedClosure5 16 v).1) := by decide +kernel

theorem rootedClosureValid5_17 : ∀ v,
  (rootedClosure5 17 v).2.Valid (appendParent (rootedCodes5 17) v)
    (rootedCodes6 (rootedClosure5 17 v).1) := by decide +kernel

theorem rootedClosureValid5_18 : ∀ v,
  (rootedClosure5 18 v).2.Valid (appendParent (rootedCodes5 18) v)
    (rootedCodes6 (rootedClosure5 18 v).1) := by decide +kernel

theorem rootedClosureValid5_19 : ∀ v,
  (rootedClosure5 19 v).2.Valid (appendParent (rootedCodes5 19) v)
    (rootedCodes6 (rootedClosure5 19 v).1) := by decide +kernel

theorem rootedClosureValid5 : ∀ i v,
  (rootedClosure5 i v).2.Valid (appendParent (rootedCodes5 i) v)
    (rootedCodes6 (rootedClosure5 i v).1) := by
  intro i
  fin_cases i
  · exact rootedClosureValid5_0
  · exact rootedClosureValid5_1
  · exact rootedClosureValid5_2
  · exact rootedClosureValid5_3
  · exact rootedClosureValid5_4
  · exact rootedClosureValid5_5
  · exact rootedClosureValid5_6
  · exact rootedClosureValid5_7
  · exact rootedClosureValid5_8
  · exact rootedClosureValid5_9
  · exact rootedClosureValid5_10
  · exact rootedClosureValid5_11
  · exact rootedClosureValid5_12
  · exact rootedClosureValid5_13
  · exact rootedClosureValid5_14
  · exact rootedClosureValid5_15
  · exact rootedClosureValid5_16
  · exact rootedClosureValid5_17
  · exact rootedClosureValid5_18
  · exact rootedClosureValid5_19

end ExactPath.TipGap.Finite
