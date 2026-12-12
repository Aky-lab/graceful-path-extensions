import ExactPath.TipGapNinePair38
import ExactPath.TipGapNineMoveFastCheck
import ExactPath.TipGapNineTwinSymmetry

namespace ExactPath.TipGap.Finite
set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option Elab.async false

theorem nineJointBase3_8_0 : nineJointPossible [3,8,2,5,6,0,1,4,7]=false := by decide +kernel
theorem nineAdjacentBase3_8_0 : nineAdjacentPossible [3,8,2,5,6,0,1,4,7]=false := by decide +kernel
theorem nineSequentialBase3_8_0 : nineSequentialPossible [3,8,2,5,6,0,1,4,7]=false := by decide +kernel
theorem nineJointBase3_8_1 : nineJointPossible [3,8,2,5,6,1,0,7,4]=false := by decide +kernel
theorem nineAdjacentBase3_8_1 : nineAdjacentPossible [3,8,2,5,6,1,0,7,4]=false := by decide +kernel
theorem nineSequentialBase3_8_1 : nineSequentialPossible [3,8,2,5,6,1,0,7,4]=false := by decide +kernel
theorem nineJointBase3_8_2 : nineJointPossible [3,8,2,5,7,1,0,4,6]=false := by decide +kernel
theorem nineAdjacentBase3_8_2 : nineAdjacentPossible [3,8,2,5,7,1,0,4,6]=false := by decide +kernel
theorem nineSequentialBase3_8_2 : nineSequentialPossible [3,8,2,5,7,1,0,4,6]=false := by decide +kernel
theorem nineJointBase3_8_3 : nineJointPossible [3,8,2,5,7,0,1,6,4]=false := by decide +kernel
theorem nineAdjacentBase3_8_3 : nineAdjacentPossible [3,8,2,5,7,0,1,6,4]=false := by decide +kernel
theorem nineSequentialBase3_8_3 : nineSequentialPossible [3,8,2,5,7,0,1,6,4]=false := by decide +kernel
theorem nineJointFlag3_8_0 : nineJointPossible [3,8,2,5,6,0,1,4,7]=false := (nineJointPossible_leaf_perm 3 8 2 5 6 0 1 4 7 2 5 6 (by decide)).trans nineJointBase3_8_0
theorem nineAdjacentFlag3_8_0 : nineAdjacentPossible [3,8,2,5,6,0,1,4,7]=false := (nineAdjacentPossible_leaf_perm 3 8 2 5 6 0 1 4 7 2 5 6 (by decide)).trans nineAdjacentBase3_8_0
theorem nineSequentialFlag3_8_0 : nineSequentialPossible [3,8,2,5,6,0,1,4,7]=false := (nineSequentialPossible_leaf_perm 3 8 2 5 6 0 1 4 7 2 5 6 (by decide)).trans nineSequentialBase3_8_0
theorem nineJointFlag3_8_1 : nineJointPossible [3,8,5,2,6,0,1,4,7]=false := (nineJointPossible_leaf_perm 3 8 5 2 6 0 1 4 7 2 5 6 (by decide)).trans nineJointBase3_8_0
theorem nineAdjacentFlag3_8_1 : nineAdjacentPossible [3,8,5,2,6,0,1,4,7]=false := (nineAdjacentPossible_leaf_perm 3 8 5 2 6 0 1 4 7 2 5 6 (by decide)).trans nineAdjacentBase3_8_0
theorem nineSequentialFlag3_8_1 : nineSequentialPossible [3,8,5,2,6,0,1,4,7]=false := (nineSequentialPossible_leaf_perm 3 8 5 2 6 0 1 4 7 2 5 6 (by decide)).trans nineSequentialBase3_8_0
theorem nineJointFlag3_8_2 : nineJointPossible [3,8,5,6,2,0,1,4,7]=false := (nineJointPossible_leaf_perm 3 8 5 6 2 0 1 4 7 2 5 6 (by decide)).trans nineJointBase3_8_0
theorem nineAdjacentFlag3_8_2 : nineAdjacentPossible [3,8,5,6,2,0,1,4,7]=false := (nineAdjacentPossible_leaf_perm 3 8 5 6 2 0 1 4 7 2 5 6 (by decide)).trans nineAdjacentBase3_8_0
theorem nineSequentialFlag3_8_2 : nineSequentialPossible [3,8,5,6,2,0,1,4,7]=false := (nineSequentialPossible_leaf_perm 3 8 5 6 2 0 1 4 7 2 5 6 (by decide)).trans nineSequentialBase3_8_0
theorem nineJointFlag3_8_3 : nineJointPossible [3,8,2,5,6,1,0,7,4]=false := (nineJointPossible_leaf_perm 3 8 2 5 6 1 0 7 4 2 5 6 (by decide)).trans nineJointBase3_8_1
theorem nineAdjacentFlag3_8_3 : nineAdjacentPossible [3,8,2,5,6,1,0,7,4]=false := (nineAdjacentPossible_leaf_perm 3 8 2 5 6 1 0 7 4 2 5 6 (by decide)).trans nineAdjacentBase3_8_1
theorem nineSequentialFlag3_8_3 : nineSequentialPossible [3,8,2,5,6,1,0,7,4]=false := (nineSequentialPossible_leaf_perm 3 8 2 5 6 1 0 7 4 2 5 6 (by decide)).trans nineSequentialBase3_8_1
theorem nineJointFlag3_8_4 : nineJointPossible [3,8,5,2,6,1,0,7,4]=false := (nineJointPossible_leaf_perm 3 8 5 2 6 1 0 7 4 2 5 6 (by decide)).trans nineJointBase3_8_1
theorem nineAdjacentFlag3_8_4 : nineAdjacentPossible [3,8,5,2,6,1,0,7,4]=false := (nineAdjacentPossible_leaf_perm 3 8 5 2 6 1 0 7 4 2 5 6 (by decide)).trans nineAdjacentBase3_8_1
theorem nineSequentialFlag3_8_4 : nineSequentialPossible [3,8,5,2,6,1,0,7,4]=false := (nineSequentialPossible_leaf_perm 3 8 5 2 6 1 0 7 4 2 5 6 (by decide)).trans nineSequentialBase3_8_1
theorem nineJointFlag3_8_5 : nineJointPossible [3,8,5,6,2,1,0,7,4]=false := (nineJointPossible_leaf_perm 3 8 5 6 2 1 0 7 4 2 5 6 (by decide)).trans nineJointBase3_8_1
theorem nineAdjacentFlag3_8_5 : nineAdjacentPossible [3,8,5,6,2,1,0,7,4]=false := (nineAdjacentPossible_leaf_perm 3 8 5 6 2 1 0 7 4 2 5 6 (by decide)).trans nineAdjacentBase3_8_1
theorem nineSequentialFlag3_8_5 : nineSequentialPossible [3,8,5,6,2,1,0,7,4]=false := (nineSequentialPossible_leaf_perm 3 8 5 6 2 1 0 7 4 2 5 6 (by decide)).trans nineSequentialBase3_8_1
theorem nineJointFlag3_8_6 : nineJointPossible [3,8,2,6,5,0,1,4,7]=false := (nineJointPossible_leaf_perm 3 8 2 6 5 0 1 4 7 2 5 6 (by decide)).trans nineJointBase3_8_0
theorem nineAdjacentFlag3_8_6 : nineAdjacentPossible [3,8,2,6,5,0,1,4,7]=false := (nineAdjacentPossible_leaf_perm 3 8 2 6 5 0 1 4 7 2 5 6 (by decide)).trans nineAdjacentBase3_8_0
theorem nineSequentialFlag3_8_6 : nineSequentialPossible [3,8,2,6,5,0,1,4,7]=false := (nineSequentialPossible_leaf_perm 3 8 2 6 5 0 1 4 7 2 5 6 (by decide)).trans nineSequentialBase3_8_0
theorem nineJointFlag3_8_7 : nineJointPossible [3,8,6,2,5,0,1,4,7]=false := (nineJointPossible_leaf_perm 3 8 6 2 5 0 1 4 7 2 5 6 (by decide)).trans nineJointBase3_8_0
theorem nineAdjacentFlag3_8_7 : nineAdjacentPossible [3,8,6,2,5,0,1,4,7]=false := (nineAdjacentPossible_leaf_perm 3 8 6 2 5 0 1 4 7 2 5 6 (by decide)).trans nineAdjacentBase3_8_0
theorem nineSequentialFlag3_8_7 : nineSequentialPossible [3,8,6,2,5,0,1,4,7]=false := (nineSequentialPossible_leaf_perm 3 8 6 2 5 0 1 4 7 2 5 6 (by decide)).trans nineSequentialBase3_8_0
theorem nineJointFlag3_8_8 : nineJointPossible [3,8,6,5,2,0,1,4,7]=false := (nineJointPossible_leaf_perm 3 8 6 5 2 0 1 4 7 2 5 6 (by decide)).trans nineJointBase3_8_0
theorem nineAdjacentFlag3_8_8 : nineAdjacentPossible [3,8,6,5,2,0,1,4,7]=false := (nineAdjacentPossible_leaf_perm 3 8 6 5 2 0 1 4 7 2 5 6 (by decide)).trans nineAdjacentBase3_8_0
theorem nineSequentialFlag3_8_8 : nineSequentialPossible [3,8,6,5,2,0,1,4,7]=false := (nineSequentialPossible_leaf_perm 3 8 6 5 2 0 1 4 7 2 5 6 (by decide)).trans nineSequentialBase3_8_0
theorem nineJointFlag3_8_9 : nineJointPossible [3,8,2,6,5,1,0,7,4]=false := (nineJointPossible_leaf_perm 3 8 2 6 5 1 0 7 4 2 5 6 (by decide)).trans nineJointBase3_8_1
theorem nineAdjacentFlag3_8_9 : nineAdjacentPossible [3,8,2,6,5,1,0,7,4]=false := (nineAdjacentPossible_leaf_perm 3 8 2 6 5 1 0 7 4 2 5 6 (by decide)).trans nineAdjacentBase3_8_1
theorem nineSequentialFlag3_8_9 : nineSequentialPossible [3,8,2,6,5,1,0,7,4]=false := (nineSequentialPossible_leaf_perm 3 8 2 6 5 1 0 7 4 2 5 6 (by decide)).trans nineSequentialBase3_8_1
theorem nineJointFlag3_8_10 : nineJointPossible [3,8,6,2,5,1,0,7,4]=false := (nineJointPossible_leaf_perm 3 8 6 2 5 1 0 7 4 2 5 6 (by decide)).trans nineJointBase3_8_1
theorem nineAdjacentFlag3_8_10 : nineAdjacentPossible [3,8,6,2,5,1,0,7,4]=false := (nineAdjacentPossible_leaf_perm 3 8 6 2 5 1 0 7 4 2 5 6 (by decide)).trans nineAdjacentBase3_8_1
theorem nineSequentialFlag3_8_10 : nineSequentialPossible [3,8,6,2,5,1,0,7,4]=false := (nineSequentialPossible_leaf_perm 3 8 6 2 5 1 0 7 4 2 5 6 (by decide)).trans nineSequentialBase3_8_1
theorem nineJointFlag3_8_11 : nineJointPossible [3,8,6,5,2,1,0,7,4]=false := (nineJointPossible_leaf_perm 3 8 6 5 2 1 0 7 4 2 5 6 (by decide)).trans nineJointBase3_8_1
theorem nineAdjacentFlag3_8_11 : nineAdjacentPossible [3,8,6,5,2,1,0,7,4]=false := (nineAdjacentPossible_leaf_perm 3 8 6 5 2 1 0 7 4 2 5 6 (by decide)).trans nineAdjacentBase3_8_1
theorem nineSequentialFlag3_8_11 : nineSequentialPossible [3,8,6,5,2,1,0,7,4]=false := (nineSequentialPossible_leaf_perm 3 8 6 5 2 1 0 7 4 2 5 6 (by decide)).trans nineSequentialBase3_8_1
theorem nineJointFlag3_8_12 : nineJointPossible [3,8,2,5,7,1,0,4,6]=false := (nineJointPossible_leaf_perm 3 8 2 5 7 1 0 4 6 2 5 7 (by decide)).trans nineJointBase3_8_2
theorem nineAdjacentFlag3_8_12 : nineAdjacentPossible [3,8,2,5,7,1,0,4,6]=false := (nineAdjacentPossible_leaf_perm 3 8 2 5 7 1 0 4 6 2 5 7 (by decide)).trans nineAdjacentBase3_8_2
theorem nineSequentialFlag3_8_12 : nineSequentialPossible [3,8,2,5,7,1,0,4,6]=false := (nineSequentialPossible_leaf_perm 3 8 2 5 7 1 0 4 6 2 5 7 (by decide)).trans nineSequentialBase3_8_2
theorem nineJointFlag3_8_13 : nineJointPossible [3,8,5,2,7,1,0,4,6]=false := (nineJointPossible_leaf_perm 3 8 5 2 7 1 0 4 6 2 5 7 (by decide)).trans nineJointBase3_8_2
theorem nineAdjacentFlag3_8_13 : nineAdjacentPossible [3,8,5,2,7,1,0,4,6]=false := (nineAdjacentPossible_leaf_perm 3 8 5 2 7 1 0 4 6 2 5 7 (by decide)).trans nineAdjacentBase3_8_2
theorem nineSequentialFlag3_8_13 : nineSequentialPossible [3,8,5,2,7,1,0,4,6]=false := (nineSequentialPossible_leaf_perm 3 8 5 2 7 1 0 4 6 2 5 7 (by decide)).trans nineSequentialBase3_8_2
theorem nineJointFlag3_8_14 : nineJointPossible [3,8,5,7,2,1,0,4,6]=false := (nineJointPossible_leaf_perm 3 8 5 7 2 1 0 4 6 2 5 7 (by decide)).trans nineJointBase3_8_2
theorem nineAdjacentFlag3_8_14 : nineAdjacentPossible [3,8,5,7,2,1,0,4,6]=false := (nineAdjacentPossible_leaf_perm 3 8 5 7 2 1 0 4 6 2 5 7 (by decide)).trans nineAdjacentBase3_8_2
theorem nineSequentialFlag3_8_14 : nineSequentialPossible [3,8,5,7,2,1,0,4,6]=false := (nineSequentialPossible_leaf_perm 3 8 5 7 2 1 0 4 6 2 5 7 (by decide)).trans nineSequentialBase3_8_2
theorem nineJointFlag3_8_15 : nineJointPossible [3,8,2,5,7,0,1,6,4]=false := (nineJointPossible_leaf_perm 3 8 2 5 7 0 1 6 4 2 5 7 (by decide)).trans nineJointBase3_8_3
theorem nineAdjacentFlag3_8_15 : nineAdjacentPossible [3,8,2,5,7,0,1,6,4]=false := (nineAdjacentPossible_leaf_perm 3 8 2 5 7 0 1 6 4 2 5 7 (by decide)).trans nineAdjacentBase3_8_3
theorem nineSequentialFlag3_8_15 : nineSequentialPossible [3,8,2,5,7,0,1,6,4]=false := (nineSequentialPossible_leaf_perm 3 8 2 5 7 0 1 6 4 2 5 7 (by decide)).trans nineSequentialBase3_8_3
theorem nineJointFlag3_8_16 : nineJointPossible [3,8,5,2,7,0,1,6,4]=false := (nineJointPossible_leaf_perm 3 8 5 2 7 0 1 6 4 2 5 7 (by decide)).trans nineJointBase3_8_3
theorem nineAdjacentFlag3_8_16 : nineAdjacentPossible [3,8,5,2,7,0,1,6,4]=false := (nineAdjacentPossible_leaf_perm 3 8 5 2 7 0 1 6 4 2 5 7 (by decide)).trans nineAdjacentBase3_8_3
theorem nineSequentialFlag3_8_16 : nineSequentialPossible [3,8,5,2,7,0,1,6,4]=false := (nineSequentialPossible_leaf_perm 3 8 5 2 7 0 1 6 4 2 5 7 (by decide)).trans nineSequentialBase3_8_3
theorem nineJointFlag3_8_17 : nineJointPossible [3,8,5,7,2,0,1,6,4]=false := (nineJointPossible_leaf_perm 3 8 5 7 2 0 1 6 4 2 5 7 (by decide)).trans nineJointBase3_8_3
theorem nineAdjacentFlag3_8_17 : nineAdjacentPossible [3,8,5,7,2,0,1,6,4]=false := (nineAdjacentPossible_leaf_perm 3 8 5 7 2 0 1 6 4 2 5 7 (by decide)).trans nineAdjacentBase3_8_3
theorem nineSequentialFlag3_8_17 : nineSequentialPossible [3,8,5,7,2,0,1,6,4]=false := (nineSequentialPossible_leaf_perm 3 8 5 7 2 0 1 6 4 2 5 7 (by decide)).trans nineSequentialBase3_8_3
theorem nineJointFlag3_8_18 : nineJointPossible [3,8,2,7,5,1,0,4,6]=false := (nineJointPossible_leaf_perm 3 8 2 7 5 1 0 4 6 2 5 7 (by decide)).trans nineJointBase3_8_2
theorem nineAdjacentFlag3_8_18 : nineAdjacentPossible [3,8,2,7,5,1,0,4,6]=false := (nineAdjacentPossible_leaf_perm 3 8 2 7 5 1 0 4 6 2 5 7 (by decide)).trans nineAdjacentBase3_8_2
theorem nineSequentialFlag3_8_18 : nineSequentialPossible [3,8,2,7,5,1,0,4,6]=false := (nineSequentialPossible_leaf_perm 3 8 2 7 5 1 0 4 6 2 5 7 (by decide)).trans nineSequentialBase3_8_2
theorem nineJointFlag3_8_19 : nineJointPossible [3,8,7,2,5,1,0,4,6]=false := (nineJointPossible_leaf_perm 3 8 7 2 5 1 0 4 6 2 5 7 (by decide)).trans nineJointBase3_8_2
theorem nineAdjacentFlag3_8_19 : nineAdjacentPossible [3,8,7,2,5,1,0,4,6]=false := (nineAdjacentPossible_leaf_perm 3 8 7 2 5 1 0 4 6 2 5 7 (by decide)).trans nineAdjacentBase3_8_2
theorem nineSequentialFlag3_8_19 : nineSequentialPossible [3,8,7,2,5,1,0,4,6]=false := (nineSequentialPossible_leaf_perm 3 8 7 2 5 1 0 4 6 2 5 7 (by decide)).trans nineSequentialBase3_8_2
theorem nineJointFlag3_8_20 : nineJointPossible [3,8,7,5,2,1,0,4,6]=false := (nineJointPossible_leaf_perm 3 8 7 5 2 1 0 4 6 2 5 7 (by decide)).trans nineJointBase3_8_2
theorem nineAdjacentFlag3_8_20 : nineAdjacentPossible [3,8,7,5,2,1,0,4,6]=false := (nineAdjacentPossible_leaf_perm 3 8 7 5 2 1 0 4 6 2 5 7 (by decide)).trans nineAdjacentBase3_8_2
theorem nineSequentialFlag3_8_20 : nineSequentialPossible [3,8,7,5,2,1,0,4,6]=false := (nineSequentialPossible_leaf_perm 3 8 7 5 2 1 0 4 6 2 5 7 (by decide)).trans nineSequentialBase3_8_2
theorem nineJointFlag3_8_21 : nineJointPossible [3,8,2,7,5,0,1,6,4]=false := (nineJointPossible_leaf_perm 3 8 2 7 5 0 1 6 4 2 5 7 (by decide)).trans nineJointBase3_8_3
theorem nineAdjacentFlag3_8_21 : nineAdjacentPossible [3,8,2,7,5,0,1,6,4]=false := (nineAdjacentPossible_leaf_perm 3 8 2 7 5 0 1 6 4 2 5 7 (by decide)).trans nineAdjacentBase3_8_3
theorem nineSequentialFlag3_8_21 : nineSequentialPossible [3,8,2,7,5,0,1,6,4]=false := (nineSequentialPossible_leaf_perm 3 8 2 7 5 0 1 6 4 2 5 7 (by decide)).trans nineSequentialBase3_8_3
theorem nineJointFlag3_8_22 : nineJointPossible [3,8,7,2,5,0,1,6,4]=false := (nineJointPossible_leaf_perm 3 8 7 2 5 0 1 6 4 2 5 7 (by decide)).trans nineJointBase3_8_3
theorem nineAdjacentFlag3_8_22 : nineAdjacentPossible [3,8,7,2,5,0,1,6,4]=false := (nineAdjacentPossible_leaf_perm 3 8 7 2 5 0 1 6 4 2 5 7 (by decide)).trans nineAdjacentBase3_8_3
theorem nineSequentialFlag3_8_22 : nineSequentialPossible [3,8,7,2,5,0,1,6,4]=false := (nineSequentialPossible_leaf_perm 3 8 7 2 5 0 1 6 4 2 5 7 (by decide)).trans nineSequentialBase3_8_3
theorem nineJointFlag3_8_23 : nineJointPossible [3,8,7,5,2,0,1,6,4]=false := (nineJointPossible_leaf_perm 3 8 7 5 2 0 1 6 4 2 5 7 (by decide)).trans nineJointBase3_8_3
theorem nineAdjacentFlag3_8_23 : nineAdjacentPossible [3,8,7,5,2,0,1,6,4]=false := (nineAdjacentPossible_leaf_perm 3 8 7 5 2 0 1 6 4 2 5 7 (by decide)).trans nineAdjacentBase3_8_3
theorem nineSequentialFlag3_8_23 : nineSequentialPossible [3,8,7,5,2,0,1,6,4]=false := (nineSequentialPossible_leaf_perm 3 8 7 5 2 0 1 6 4 2 5 7 (by decide)).trans nineSequentialBase3_8_3

end ExactPath.TipGap.Finite
