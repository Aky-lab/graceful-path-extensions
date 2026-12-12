import ExactPath.TipGapRootedClosureData6

namespace ExactPath.TipGap.Finite
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option Elab.async false

theorem rootedGood6 : ∀ i, GoodParent (rootedCodes6 i) := by decide +kernel
theorem rootedMovesValid6 : ∀ i, (rootedMoves6 i).Valid (rootedCodes6 i) 0 := by decide +kernel

theorem rootedClosureValid6_0 : ∀ v,
  (rootedClosure6 0 v).2.Valid (appendParent (rootedCodes6 0) v)
    (rootedCodes7 (rootedClosure6 0 v).1) := by decide +kernel

theorem rootedClosureValid6_1 : ∀ v,
  (rootedClosure6 1 v).2.Valid (appendParent (rootedCodes6 1) v)
    (rootedCodes7 (rootedClosure6 1 v).1) := by decide +kernel

theorem rootedClosureValid6_2 : ∀ v,
  (rootedClosure6 2 v).2.Valid (appendParent (rootedCodes6 2) v)
    (rootedCodes7 (rootedClosure6 2 v).1) := by decide +kernel

theorem rootedClosureValid6_3 : ∀ v,
  (rootedClosure6 3 v).2.Valid (appendParent (rootedCodes6 3) v)
    (rootedCodes7 (rootedClosure6 3 v).1) := by decide +kernel

theorem rootedClosureValid6_4 : ∀ v,
  (rootedClosure6 4 v).2.Valid (appendParent (rootedCodes6 4) v)
    (rootedCodes7 (rootedClosure6 4 v).1) := by decide +kernel

theorem rootedClosureValid6_5 : ∀ v,
  (rootedClosure6 5 v).2.Valid (appendParent (rootedCodes6 5) v)
    (rootedCodes7 (rootedClosure6 5 v).1) := by decide +kernel

theorem rootedClosureValid6_6 : ∀ v,
  (rootedClosure6 6 v).2.Valid (appendParent (rootedCodes6 6) v)
    (rootedCodes7 (rootedClosure6 6 v).1) := by decide +kernel

theorem rootedClosureValid6_7 : ∀ v,
  (rootedClosure6 7 v).2.Valid (appendParent (rootedCodes6 7) v)
    (rootedCodes7 (rootedClosure6 7 v).1) := by decide +kernel

theorem rootedClosureValid6_8 : ∀ v,
  (rootedClosure6 8 v).2.Valid (appendParent (rootedCodes6 8) v)
    (rootedCodes7 (rootedClosure6 8 v).1) := by decide +kernel

theorem rootedClosureValid6_9 : ∀ v,
  (rootedClosure6 9 v).2.Valid (appendParent (rootedCodes6 9) v)
    (rootedCodes7 (rootedClosure6 9 v).1) := by decide +kernel

theorem rootedClosureValid6_10 : ∀ v,
  (rootedClosure6 10 v).2.Valid (appendParent (rootedCodes6 10) v)
    (rootedCodes7 (rootedClosure6 10 v).1) := by decide +kernel

theorem rootedClosureValid6_11 : ∀ v,
  (rootedClosure6 11 v).2.Valid (appendParent (rootedCodes6 11) v)
    (rootedCodes7 (rootedClosure6 11 v).1) := by decide +kernel

theorem rootedClosureValid6_12 : ∀ v,
  (rootedClosure6 12 v).2.Valid (appendParent (rootedCodes6 12) v)
    (rootedCodes7 (rootedClosure6 12 v).1) := by decide +kernel

theorem rootedClosureValid6_13 : ∀ v,
  (rootedClosure6 13 v).2.Valid (appendParent (rootedCodes6 13) v)
    (rootedCodes7 (rootedClosure6 13 v).1) := by decide +kernel

theorem rootedClosureValid6_14 : ∀ v,
  (rootedClosure6 14 v).2.Valid (appendParent (rootedCodes6 14) v)
    (rootedCodes7 (rootedClosure6 14 v).1) := by decide +kernel

theorem rootedClosureValid6_15 : ∀ v,
  (rootedClosure6 15 v).2.Valid (appendParent (rootedCodes6 15) v)
    (rootedCodes7 (rootedClosure6 15 v).1) := by decide +kernel

theorem rootedClosureValid6_16 : ∀ v,
  (rootedClosure6 16 v).2.Valid (appendParent (rootedCodes6 16) v)
    (rootedCodes7 (rootedClosure6 16 v).1) := by decide +kernel

theorem rootedClosureValid6_17 : ∀ v,
  (rootedClosure6 17 v).2.Valid (appendParent (rootedCodes6 17) v)
    (rootedCodes7 (rootedClosure6 17 v).1) := by decide +kernel

theorem rootedClosureValid6_18 : ∀ v,
  (rootedClosure6 18 v).2.Valid (appendParent (rootedCodes6 18) v)
    (rootedCodes7 (rootedClosure6 18 v).1) := by decide +kernel

theorem rootedClosureValid6_19 : ∀ v,
  (rootedClosure6 19 v).2.Valid (appendParent (rootedCodes6 19) v)
    (rootedCodes7 (rootedClosure6 19 v).1) := by decide +kernel

theorem rootedClosureValid6_20 : ∀ v,
  (rootedClosure6 20 v).2.Valid (appendParent (rootedCodes6 20) v)
    (rootedCodes7 (rootedClosure6 20 v).1) := by decide +kernel

theorem rootedClosureValid6_21 : ∀ v,
  (rootedClosure6 21 v).2.Valid (appendParent (rootedCodes6 21) v)
    (rootedCodes7 (rootedClosure6 21 v).1) := by decide +kernel

theorem rootedClosureValid6_22 : ∀ v,
  (rootedClosure6 22 v).2.Valid (appendParent (rootedCodes6 22) v)
    (rootedCodes7 (rootedClosure6 22 v).1) := by decide +kernel

theorem rootedClosureValid6_23 : ∀ v,
  (rootedClosure6 23 v).2.Valid (appendParent (rootedCodes6 23) v)
    (rootedCodes7 (rootedClosure6 23 v).1) := by decide +kernel

theorem rootedClosureValid6_24 : ∀ v,
  (rootedClosure6 24 v).2.Valid (appendParent (rootedCodes6 24) v)
    (rootedCodes7 (rootedClosure6 24 v).1) := by decide +kernel

theorem rootedClosureValid6_25 : ∀ v,
  (rootedClosure6 25 v).2.Valid (appendParent (rootedCodes6 25) v)
    (rootedCodes7 (rootedClosure6 25 v).1) := by decide +kernel

theorem rootedClosureValid6_26 : ∀ v,
  (rootedClosure6 26 v).2.Valid (appendParent (rootedCodes6 26) v)
    (rootedCodes7 (rootedClosure6 26 v).1) := by decide +kernel

theorem rootedClosureValid6_27 : ∀ v,
  (rootedClosure6 27 v).2.Valid (appendParent (rootedCodes6 27) v)
    (rootedCodes7 (rootedClosure6 27 v).1) := by decide +kernel

theorem rootedClosureValid6_28 : ∀ v,
  (rootedClosure6 28 v).2.Valid (appendParent (rootedCodes6 28) v)
    (rootedCodes7 (rootedClosure6 28 v).1) := by decide +kernel

theorem rootedClosureValid6_29 : ∀ v,
  (rootedClosure6 29 v).2.Valid (appendParent (rootedCodes6 29) v)
    (rootedCodes7 (rootedClosure6 29 v).1) := by decide +kernel

theorem rootedClosureValid6_30 : ∀ v,
  (rootedClosure6 30 v).2.Valid (appendParent (rootedCodes6 30) v)
    (rootedCodes7 (rootedClosure6 30 v).1) := by decide +kernel

theorem rootedClosureValid6_31 : ∀ v,
  (rootedClosure6 31 v).2.Valid (appendParent (rootedCodes6 31) v)
    (rootedCodes7 (rootedClosure6 31 v).1) := by decide +kernel

theorem rootedClosureValid6_32 : ∀ v,
  (rootedClosure6 32 v).2.Valid (appendParent (rootedCodes6 32) v)
    (rootedCodes7 (rootedClosure6 32 v).1) := by decide +kernel

theorem rootedClosureValid6_33 : ∀ v,
  (rootedClosure6 33 v).2.Valid (appendParent (rootedCodes6 33) v)
    (rootedCodes7 (rootedClosure6 33 v).1) := by decide +kernel

theorem rootedClosureValid6_34 : ∀ v,
  (rootedClosure6 34 v).2.Valid (appendParent (rootedCodes6 34) v)
    (rootedCodes7 (rootedClosure6 34 v).1) := by decide +kernel

theorem rootedClosureValid6_35 : ∀ v,
  (rootedClosure6 35 v).2.Valid (appendParent (rootedCodes6 35) v)
    (rootedCodes7 (rootedClosure6 35 v).1) := by decide +kernel

theorem rootedClosureValid6_36 : ∀ v,
  (rootedClosure6 36 v).2.Valid (appendParent (rootedCodes6 36) v)
    (rootedCodes7 (rootedClosure6 36 v).1) := by decide +kernel

theorem rootedClosureValid6_37 : ∀ v,
  (rootedClosure6 37 v).2.Valid (appendParent (rootedCodes6 37) v)
    (rootedCodes7 (rootedClosure6 37 v).1) := by decide +kernel

theorem rootedClosureValid6_38 : ∀ v,
  (rootedClosure6 38 v).2.Valid (appendParent (rootedCodes6 38) v)
    (rootedCodes7 (rootedClosure6 38 v).1) := by decide +kernel

theorem rootedClosureValid6_39 : ∀ v,
  (rootedClosure6 39 v).2.Valid (appendParent (rootedCodes6 39) v)
    (rootedCodes7 (rootedClosure6 39 v).1) := by decide +kernel

theorem rootedClosureValid6_40 : ∀ v,
  (rootedClosure6 40 v).2.Valid (appendParent (rootedCodes6 40) v)
    (rootedCodes7 (rootedClosure6 40 v).1) := by decide +kernel

theorem rootedClosureValid6_41 : ∀ v,
  (rootedClosure6 41 v).2.Valid (appendParent (rootedCodes6 41) v)
    (rootedCodes7 (rootedClosure6 41 v).1) := by decide +kernel

theorem rootedClosureValid6_42 : ∀ v,
  (rootedClosure6 42 v).2.Valid (appendParent (rootedCodes6 42) v)
    (rootedCodes7 (rootedClosure6 42 v).1) := by decide +kernel

theorem rootedClosureValid6_43 : ∀ v,
  (rootedClosure6 43 v).2.Valid (appendParent (rootedCodes6 43) v)
    (rootedCodes7 (rootedClosure6 43 v).1) := by decide +kernel

theorem rootedClosureValid6_44 : ∀ v,
  (rootedClosure6 44 v).2.Valid (appendParent (rootedCodes6 44) v)
    (rootedCodes7 (rootedClosure6 44 v).1) := by decide +kernel

theorem rootedClosureValid6_45 : ∀ v,
  (rootedClosure6 45 v).2.Valid (appendParent (rootedCodes6 45) v)
    (rootedCodes7 (rootedClosure6 45 v).1) := by decide +kernel

theorem rootedClosureValid6_46 : ∀ v,
  (rootedClosure6 46 v).2.Valid (appendParent (rootedCodes6 46) v)
    (rootedCodes7 (rootedClosure6 46 v).1) := by decide +kernel

theorem rootedClosureValid6_47 : ∀ v,
  (rootedClosure6 47 v).2.Valid (appendParent (rootedCodes6 47) v)
    (rootedCodes7 (rootedClosure6 47 v).1) := by decide +kernel

theorem rootedClosureValid6 : ∀ i v,
  (rootedClosure6 i v).2.Valid (appendParent (rootedCodes6 i) v)
    (rootedCodes7 (rootedClosure6 i v).1) := by
  intro i
  fin_cases i
  · exact rootedClosureValid6_0
  · exact rootedClosureValid6_1
  · exact rootedClosureValid6_2
  · exact rootedClosureValid6_3
  · exact rootedClosureValid6_4
  · exact rootedClosureValid6_5
  · exact rootedClosureValid6_6
  · exact rootedClosureValid6_7
  · exact rootedClosureValid6_8
  · exact rootedClosureValid6_9
  · exact rootedClosureValid6_10
  · exact rootedClosureValid6_11
  · exact rootedClosureValid6_12
  · exact rootedClosureValid6_13
  · exact rootedClosureValid6_14
  · exact rootedClosureValid6_15
  · exact rootedClosureValid6_16
  · exact rootedClosureValid6_17
  · exact rootedClosureValid6_18
  · exact rootedClosureValid6_19
  · exact rootedClosureValid6_20
  · exact rootedClosureValid6_21
  · exact rootedClosureValid6_22
  · exact rootedClosureValid6_23
  · exact rootedClosureValid6_24
  · exact rootedClosureValid6_25
  · exact rootedClosureValid6_26
  · exact rootedClosureValid6_27
  · exact rootedClosureValid6_28
  · exact rootedClosureValid6_29
  · exact rootedClosureValid6_30
  · exact rootedClosureValid6_31
  · exact rootedClosureValid6_32
  · exact rootedClosureValid6_33
  · exact rootedClosureValid6_34
  · exact rootedClosureValid6_35
  · exact rootedClosureValid6_36
  · exact rootedClosureValid6_37
  · exact rootedClosureValid6_38
  · exact rootedClosureValid6_39
  · exact rootedClosureValid6_40
  · exact rootedClosureValid6_41
  · exact rootedClosureValid6_42
  · exact rootedClosureValid6_43
  · exact rootedClosureValid6_44
  · exact rootedClosureValid6_45
  · exact rootedClosureValid6_46
  · exact rootedClosureValid6_47

end ExactPath.TipGap.Finite
