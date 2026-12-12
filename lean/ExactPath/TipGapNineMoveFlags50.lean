import ExactPath.TipGapNinePair50
import ExactPath.TipGapNineMoveFastCheck
import ExactPath.TipGapNineTwinSymmetry

namespace ExactPath.TipGap.Finite
set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option Elab.async false

theorem nineJointBase5_0_0 : nineJointPossible [5,0,2,3,6,7,8,1,4]=false := by decide +kernel
theorem nineAdjacentBase5_0_0 : nineAdjacentPossible [5,0,2,3,6,7,8,1,4]=false := by decide +kernel
theorem nineSequentialBase5_0_0 : nineSequentialPossible [5,0,2,3,6,7,8,1,4]=false := by decide +kernel
theorem nineJointBase5_0_1 : nineJointPossible [5,0,1,3,6,7,8,4,2]=false := by decide +kernel
theorem nineAdjacentBase5_0_1 : nineAdjacentPossible [5,0,1,3,6,7,8,4,2]=false := by decide +kernel
theorem nineSequentialBase5_0_1 : nineSequentialPossible [5,0,1,3,6,7,8,4,2]=false := by decide +kernel
theorem nineJointBase5_0_2 : nineJointPossible [5,0,2,3,6,8,7,4,1]=false := by decide +kernel
theorem nineAdjacentBase5_0_2 : nineAdjacentPossible [5,0,2,3,6,8,7,4,1]=false := by decide +kernel
theorem nineSequentialBase5_0_2 : nineSequentialPossible [5,0,2,3,6,8,7,4,1]=false := by decide +kernel
theorem nineJointBase5_0_3 : nineJointPossible [5,0,1,3,6,8,7,2,4]=false := by decide +kernel
theorem nineAdjacentBase5_0_3 : nineAdjacentPossible [5,0,1,3,6,8,7,2,4]=false := by decide +kernel
theorem nineSequentialBase5_0_3 : nineSequentialPossible [5,0,1,3,6,8,7,2,4]=false := by decide +kernel
theorem nineJointFlag5_0_0 : nineJointPossible [5,0,2,3,6,7,8,1,4]=false := (nineJointPossible_leaf_perm 5 0 2 3 6 7 8 1 4 2 3 6 (by decide)).trans nineJointBase5_0_0
theorem nineAdjacentFlag5_0_0 : nineAdjacentPossible [5,0,2,3,6,7,8,1,4]=false := (nineAdjacentPossible_leaf_perm 5 0 2 3 6 7 8 1 4 2 3 6 (by decide)).trans nineAdjacentBase5_0_0
theorem nineSequentialFlag5_0_0 : nineSequentialPossible [5,0,2,3,6,7,8,1,4]=false := (nineSequentialPossible_leaf_perm 5 0 2 3 6 7 8 1 4 2 3 6 (by decide)).trans nineSequentialBase5_0_0
theorem nineJointFlag5_0_1 : nineJointPossible [5,0,3,2,6,7,8,1,4]=false := (nineJointPossible_leaf_perm 5 0 3 2 6 7 8 1 4 2 3 6 (by decide)).trans nineJointBase5_0_0
theorem nineAdjacentFlag5_0_1 : nineAdjacentPossible [5,0,3,2,6,7,8,1,4]=false := (nineAdjacentPossible_leaf_perm 5 0 3 2 6 7 8 1 4 2 3 6 (by decide)).trans nineAdjacentBase5_0_0
theorem nineSequentialFlag5_0_1 : nineSequentialPossible [5,0,3,2,6,7,8,1,4]=false := (nineSequentialPossible_leaf_perm 5 0 3 2 6 7 8 1 4 2 3 6 (by decide)).trans nineSequentialBase5_0_0
theorem nineJointFlag5_0_2 : nineJointPossible [5,0,3,6,2,7,8,1,4]=false := (nineJointPossible_leaf_perm 5 0 3 6 2 7 8 1 4 2 3 6 (by decide)).trans nineJointBase5_0_0
theorem nineAdjacentFlag5_0_2 : nineAdjacentPossible [5,0,3,6,2,7,8,1,4]=false := (nineAdjacentPossible_leaf_perm 5 0 3 6 2 7 8 1 4 2 3 6 (by decide)).trans nineAdjacentBase5_0_0
theorem nineSequentialFlag5_0_2 : nineSequentialPossible [5,0,3,6,2,7,8,1,4]=false := (nineSequentialPossible_leaf_perm 5 0 3 6 2 7 8 1 4 2 3 6 (by decide)).trans nineSequentialBase5_0_0
theorem nineJointFlag5_0_3 : nineJointPossible [5,0,1,3,6,7,8,4,2]=false := (nineJointPossible_leaf_perm 5 0 1 3 6 7 8 4 2 1 3 6 (by decide)).trans nineJointBase5_0_1
theorem nineAdjacentFlag5_0_3 : nineAdjacentPossible [5,0,1,3,6,7,8,4,2]=false := (nineAdjacentPossible_leaf_perm 5 0 1 3 6 7 8 4 2 1 3 6 (by decide)).trans nineAdjacentBase5_0_1
theorem nineSequentialFlag5_0_3 : nineSequentialPossible [5,0,1,3,6,7,8,4,2]=false := (nineSequentialPossible_leaf_perm 5 0 1 3 6 7 8 4 2 1 3 6 (by decide)).trans nineSequentialBase5_0_1
theorem nineJointFlag5_0_4 : nineJointPossible [5,0,3,1,6,7,8,4,2]=false := (nineJointPossible_leaf_perm 5 0 3 1 6 7 8 4 2 1 3 6 (by decide)).trans nineJointBase5_0_1
theorem nineAdjacentFlag5_0_4 : nineAdjacentPossible [5,0,3,1,6,7,8,4,2]=false := (nineAdjacentPossible_leaf_perm 5 0 3 1 6 7 8 4 2 1 3 6 (by decide)).trans nineAdjacentBase5_0_1
theorem nineSequentialFlag5_0_4 : nineSequentialPossible [5,0,3,1,6,7,8,4,2]=false := (nineSequentialPossible_leaf_perm 5 0 3 1 6 7 8 4 2 1 3 6 (by decide)).trans nineSequentialBase5_0_1
theorem nineJointFlag5_0_5 : nineJointPossible [5,0,3,6,1,7,8,4,2]=false := (nineJointPossible_leaf_perm 5 0 3 6 1 7 8 4 2 1 3 6 (by decide)).trans nineJointBase5_0_1
theorem nineAdjacentFlag5_0_5 : nineAdjacentPossible [5,0,3,6,1,7,8,4,2]=false := (nineAdjacentPossible_leaf_perm 5 0 3 6 1 7 8 4 2 1 3 6 (by decide)).trans nineAdjacentBase5_0_1
theorem nineSequentialFlag5_0_5 : nineSequentialPossible [5,0,3,6,1,7,8,4,2]=false := (nineSequentialPossible_leaf_perm 5 0 3 6 1 7 8 4 2 1 3 6 (by decide)).trans nineSequentialBase5_0_1
theorem nineJointFlag5_0_6 : nineJointPossible [5,0,2,6,3,7,8,1,4]=false := (nineJointPossible_leaf_perm 5 0 2 6 3 7 8 1 4 2 3 6 (by decide)).trans nineJointBase5_0_0
theorem nineAdjacentFlag5_0_6 : nineAdjacentPossible [5,0,2,6,3,7,8,1,4]=false := (nineAdjacentPossible_leaf_perm 5 0 2 6 3 7 8 1 4 2 3 6 (by decide)).trans nineAdjacentBase5_0_0
theorem nineSequentialFlag5_0_6 : nineSequentialPossible [5,0,2,6,3,7,8,1,4]=false := (nineSequentialPossible_leaf_perm 5 0 2 6 3 7 8 1 4 2 3 6 (by decide)).trans nineSequentialBase5_0_0
theorem nineJointFlag5_0_7 : nineJointPossible [5,0,6,2,3,7,8,1,4]=false := (nineJointPossible_leaf_perm 5 0 6 2 3 7 8 1 4 2 3 6 (by decide)).trans nineJointBase5_0_0
theorem nineAdjacentFlag5_0_7 : nineAdjacentPossible [5,0,6,2,3,7,8,1,4]=false := (nineAdjacentPossible_leaf_perm 5 0 6 2 3 7 8 1 4 2 3 6 (by decide)).trans nineAdjacentBase5_0_0
theorem nineSequentialFlag5_0_7 : nineSequentialPossible [5,0,6,2,3,7,8,1,4]=false := (nineSequentialPossible_leaf_perm 5 0 6 2 3 7 8 1 4 2 3 6 (by decide)).trans nineSequentialBase5_0_0
theorem nineJointFlag5_0_8 : nineJointPossible [5,0,6,3,2,7,8,1,4]=false := (nineJointPossible_leaf_perm 5 0 6 3 2 7 8 1 4 2 3 6 (by decide)).trans nineJointBase5_0_0
theorem nineAdjacentFlag5_0_8 : nineAdjacentPossible [5,0,6,3,2,7,8,1,4]=false := (nineAdjacentPossible_leaf_perm 5 0 6 3 2 7 8 1 4 2 3 6 (by decide)).trans nineAdjacentBase5_0_0
theorem nineSequentialFlag5_0_8 : nineSequentialPossible [5,0,6,3,2,7,8,1,4]=false := (nineSequentialPossible_leaf_perm 5 0 6 3 2 7 8 1 4 2 3 6 (by decide)).trans nineSequentialBase5_0_0
theorem nineJointFlag5_0_9 : nineJointPossible [5,0,1,6,3,7,8,4,2]=false := (nineJointPossible_leaf_perm 5 0 1 6 3 7 8 4 2 1 3 6 (by decide)).trans nineJointBase5_0_1
theorem nineAdjacentFlag5_0_9 : nineAdjacentPossible [5,0,1,6,3,7,8,4,2]=false := (nineAdjacentPossible_leaf_perm 5 0 1 6 3 7 8 4 2 1 3 6 (by decide)).trans nineAdjacentBase5_0_1
theorem nineSequentialFlag5_0_9 : nineSequentialPossible [5,0,1,6,3,7,8,4,2]=false := (nineSequentialPossible_leaf_perm 5 0 1 6 3 7 8 4 2 1 3 6 (by decide)).trans nineSequentialBase5_0_1
theorem nineJointFlag5_0_10 : nineJointPossible [5,0,6,1,3,7,8,4,2]=false := (nineJointPossible_leaf_perm 5 0 6 1 3 7 8 4 2 1 3 6 (by decide)).trans nineJointBase5_0_1
theorem nineAdjacentFlag5_0_10 : nineAdjacentPossible [5,0,6,1,3,7,8,4,2]=false := (nineAdjacentPossible_leaf_perm 5 0 6 1 3 7 8 4 2 1 3 6 (by decide)).trans nineAdjacentBase5_0_1
theorem nineSequentialFlag5_0_10 : nineSequentialPossible [5,0,6,1,3,7,8,4,2]=false := (nineSequentialPossible_leaf_perm 5 0 6 1 3 7 8 4 2 1 3 6 (by decide)).trans nineSequentialBase5_0_1
theorem nineJointFlag5_0_11 : nineJointPossible [5,0,6,3,1,7,8,4,2]=false := (nineJointPossible_leaf_perm 5 0 6 3 1 7 8 4 2 1 3 6 (by decide)).trans nineJointBase5_0_1
theorem nineAdjacentFlag5_0_11 : nineAdjacentPossible [5,0,6,3,1,7,8,4,2]=false := (nineAdjacentPossible_leaf_perm 5 0 6 3 1 7 8 4 2 1 3 6 (by decide)).trans nineAdjacentBase5_0_1
theorem nineSequentialFlag5_0_11 : nineSequentialPossible [5,0,6,3,1,7,8,4,2]=false := (nineSequentialPossible_leaf_perm 5 0 6 3 1 7 8 4 2 1 3 6 (by decide)).trans nineSequentialBase5_0_1
theorem nineJointFlag5_0_12 : nineJointPossible [5,0,2,3,6,8,7,4,1]=false := (nineJointPossible_leaf_perm 5 0 2 3 6 8 7 4 1 2 3 6 (by decide)).trans nineJointBase5_0_2
theorem nineAdjacentFlag5_0_12 : nineAdjacentPossible [5,0,2,3,6,8,7,4,1]=false := (nineAdjacentPossible_leaf_perm 5 0 2 3 6 8 7 4 1 2 3 6 (by decide)).trans nineAdjacentBase5_0_2
theorem nineSequentialFlag5_0_12 : nineSequentialPossible [5,0,2,3,6,8,7,4,1]=false := (nineSequentialPossible_leaf_perm 5 0 2 3 6 8 7 4 1 2 3 6 (by decide)).trans nineSequentialBase5_0_2
theorem nineJointFlag5_0_13 : nineJointPossible [5,0,3,2,6,8,7,4,1]=false := (nineJointPossible_leaf_perm 5 0 3 2 6 8 7 4 1 2 3 6 (by decide)).trans nineJointBase5_0_2
theorem nineAdjacentFlag5_0_13 : nineAdjacentPossible [5,0,3,2,6,8,7,4,1]=false := (nineAdjacentPossible_leaf_perm 5 0 3 2 6 8 7 4 1 2 3 6 (by decide)).trans nineAdjacentBase5_0_2
theorem nineSequentialFlag5_0_13 : nineSequentialPossible [5,0,3,2,6,8,7,4,1]=false := (nineSequentialPossible_leaf_perm 5 0 3 2 6 8 7 4 1 2 3 6 (by decide)).trans nineSequentialBase5_0_2
theorem nineJointFlag5_0_14 : nineJointPossible [5,0,3,6,2,8,7,4,1]=false := (nineJointPossible_leaf_perm 5 0 3 6 2 8 7 4 1 2 3 6 (by decide)).trans nineJointBase5_0_2
theorem nineAdjacentFlag5_0_14 : nineAdjacentPossible [5,0,3,6,2,8,7,4,1]=false := (nineAdjacentPossible_leaf_perm 5 0 3 6 2 8 7 4 1 2 3 6 (by decide)).trans nineAdjacentBase5_0_2
theorem nineSequentialFlag5_0_14 : nineSequentialPossible [5,0,3,6,2,8,7,4,1]=false := (nineSequentialPossible_leaf_perm 5 0 3 6 2 8 7 4 1 2 3 6 (by decide)).trans nineSequentialBase5_0_2
theorem nineJointFlag5_0_15 : nineJointPossible [5,0,1,3,6,8,7,2,4]=false := (nineJointPossible_leaf_perm 5 0 1 3 6 8 7 2 4 1 3 6 (by decide)).trans nineJointBase5_0_3
theorem nineAdjacentFlag5_0_15 : nineAdjacentPossible [5,0,1,3,6,8,7,2,4]=false := (nineAdjacentPossible_leaf_perm 5 0 1 3 6 8 7 2 4 1 3 6 (by decide)).trans nineAdjacentBase5_0_3
theorem nineSequentialFlag5_0_15 : nineSequentialPossible [5,0,1,3,6,8,7,2,4]=false := (nineSequentialPossible_leaf_perm 5 0 1 3 6 8 7 2 4 1 3 6 (by decide)).trans nineSequentialBase5_0_3
theorem nineJointFlag5_0_16 : nineJointPossible [5,0,3,1,6,8,7,2,4]=false := (nineJointPossible_leaf_perm 5 0 3 1 6 8 7 2 4 1 3 6 (by decide)).trans nineJointBase5_0_3
theorem nineAdjacentFlag5_0_16 : nineAdjacentPossible [5,0,3,1,6,8,7,2,4]=false := (nineAdjacentPossible_leaf_perm 5 0 3 1 6 8 7 2 4 1 3 6 (by decide)).trans nineAdjacentBase5_0_3
theorem nineSequentialFlag5_0_16 : nineSequentialPossible [5,0,3,1,6,8,7,2,4]=false := (nineSequentialPossible_leaf_perm 5 0 3 1 6 8 7 2 4 1 3 6 (by decide)).trans nineSequentialBase5_0_3
theorem nineJointFlag5_0_17 : nineJointPossible [5,0,3,6,1,8,7,2,4]=false := (nineJointPossible_leaf_perm 5 0 3 6 1 8 7 2 4 1 3 6 (by decide)).trans nineJointBase5_0_3
theorem nineAdjacentFlag5_0_17 : nineAdjacentPossible [5,0,3,6,1,8,7,2,4]=false := (nineAdjacentPossible_leaf_perm 5 0 3 6 1 8 7 2 4 1 3 6 (by decide)).trans nineAdjacentBase5_0_3
theorem nineSequentialFlag5_0_17 : nineSequentialPossible [5,0,3,6,1,8,7,2,4]=false := (nineSequentialPossible_leaf_perm 5 0 3 6 1 8 7 2 4 1 3 6 (by decide)).trans nineSequentialBase5_0_3
theorem nineJointFlag5_0_18 : nineJointPossible [5,0,2,6,3,8,7,4,1]=false := (nineJointPossible_leaf_perm 5 0 2 6 3 8 7 4 1 2 3 6 (by decide)).trans nineJointBase5_0_2
theorem nineAdjacentFlag5_0_18 : nineAdjacentPossible [5,0,2,6,3,8,7,4,1]=false := (nineAdjacentPossible_leaf_perm 5 0 2 6 3 8 7 4 1 2 3 6 (by decide)).trans nineAdjacentBase5_0_2
theorem nineSequentialFlag5_0_18 : nineSequentialPossible [5,0,2,6,3,8,7,4,1]=false := (nineSequentialPossible_leaf_perm 5 0 2 6 3 8 7 4 1 2 3 6 (by decide)).trans nineSequentialBase5_0_2
theorem nineJointFlag5_0_19 : nineJointPossible [5,0,6,2,3,8,7,4,1]=false := (nineJointPossible_leaf_perm 5 0 6 2 3 8 7 4 1 2 3 6 (by decide)).trans nineJointBase5_0_2
theorem nineAdjacentFlag5_0_19 : nineAdjacentPossible [5,0,6,2,3,8,7,4,1]=false := (nineAdjacentPossible_leaf_perm 5 0 6 2 3 8 7 4 1 2 3 6 (by decide)).trans nineAdjacentBase5_0_2
theorem nineSequentialFlag5_0_19 : nineSequentialPossible [5,0,6,2,3,8,7,4,1]=false := (nineSequentialPossible_leaf_perm 5 0 6 2 3 8 7 4 1 2 3 6 (by decide)).trans nineSequentialBase5_0_2
theorem nineJointFlag5_0_20 : nineJointPossible [5,0,6,3,2,8,7,4,1]=false := (nineJointPossible_leaf_perm 5 0 6 3 2 8 7 4 1 2 3 6 (by decide)).trans nineJointBase5_0_2
theorem nineAdjacentFlag5_0_20 : nineAdjacentPossible [5,0,6,3,2,8,7,4,1]=false := (nineAdjacentPossible_leaf_perm 5 0 6 3 2 8 7 4 1 2 3 6 (by decide)).trans nineAdjacentBase5_0_2
theorem nineSequentialFlag5_0_20 : nineSequentialPossible [5,0,6,3,2,8,7,4,1]=false := (nineSequentialPossible_leaf_perm 5 0 6 3 2 8 7 4 1 2 3 6 (by decide)).trans nineSequentialBase5_0_2
theorem nineJointFlag5_0_21 : nineJointPossible [5,0,1,6,3,8,7,2,4]=false := (nineJointPossible_leaf_perm 5 0 1 6 3 8 7 2 4 1 3 6 (by decide)).trans nineJointBase5_0_3
theorem nineAdjacentFlag5_0_21 : nineAdjacentPossible [5,0,1,6,3,8,7,2,4]=false := (nineAdjacentPossible_leaf_perm 5 0 1 6 3 8 7 2 4 1 3 6 (by decide)).trans nineAdjacentBase5_0_3
theorem nineSequentialFlag5_0_21 : nineSequentialPossible [5,0,1,6,3,8,7,2,4]=false := (nineSequentialPossible_leaf_perm 5 0 1 6 3 8 7 2 4 1 3 6 (by decide)).trans nineSequentialBase5_0_3
theorem nineJointFlag5_0_22 : nineJointPossible [5,0,6,1,3,8,7,2,4]=false := (nineJointPossible_leaf_perm 5 0 6 1 3 8 7 2 4 1 3 6 (by decide)).trans nineJointBase5_0_3
theorem nineAdjacentFlag5_0_22 : nineAdjacentPossible [5,0,6,1,3,8,7,2,4]=false := (nineAdjacentPossible_leaf_perm 5 0 6 1 3 8 7 2 4 1 3 6 (by decide)).trans nineAdjacentBase5_0_3
theorem nineSequentialFlag5_0_22 : nineSequentialPossible [5,0,6,1,3,8,7,2,4]=false := (nineSequentialPossible_leaf_perm 5 0 6 1 3 8 7 2 4 1 3 6 (by decide)).trans nineSequentialBase5_0_3
theorem nineJointFlag5_0_23 : nineJointPossible [5,0,6,3,1,8,7,2,4]=false := (nineJointPossible_leaf_perm 5 0 6 3 1 8 7 2 4 1 3 6 (by decide)).trans nineJointBase5_0_3
theorem nineAdjacentFlag5_0_23 : nineAdjacentPossible [5,0,6,3,1,8,7,2,4]=false := (nineAdjacentPossible_leaf_perm 5 0 6 3 1 8 7 2 4 1 3 6 (by decide)).trans nineAdjacentBase5_0_3
theorem nineSequentialFlag5_0_23 : nineSequentialPossible [5,0,6,3,1,8,7,2,4]=false := (nineSequentialPossible_leaf_perm 5 0 6 3 1 8 7 2 4 1 3 6 (by decide)).trans nineSequentialBase5_0_3

end ExactPath.TipGap.Finite
