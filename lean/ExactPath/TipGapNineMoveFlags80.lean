import ExactPath.TipGapNinePair80
import ExactPath.TipGapNineMoveFastCheck
import ExactPath.TipGapNineTwinSymmetry

namespace ExactPath.TipGap.Finite
set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option Elab.async false

theorem nineJointBase8_0_0 : nineJointPossible [8,0,1,3,5,4,6,2,7]=true := by decide +kernel
theorem nineAdjacentBase8_0_0 : nineAdjacentPossible [8,0,1,3,5,4,6,2,7]=false := by decide +kernel
theorem nineSequentialBase8_0_0 : nineSequentialPossible [8,0,1,3,5,4,6,2,7]=false := by decide +kernel
theorem nineJointBase8_0_1 : nineJointPossible [8,0,1,3,5,6,4,7,2]=false := by decide +kernel
theorem nineAdjacentBase8_0_1 : nineAdjacentPossible [8,0,1,3,5,6,4,7,2]=false := by decide +kernel
theorem nineSequentialBase8_0_1 : nineSequentialPossible [8,0,1,3,5,6,4,7,2]=false := by decide +kernel
theorem nineJointBase8_0_2 : nineJointPossible [8,0,1,3,4,2,6,5,7]=false := by decide +kernel
theorem nineAdjacentBase8_0_2 : nineAdjacentPossible [8,0,1,3,4,2,6,5,7]=false := by decide +kernel
theorem nineSequentialBase8_0_2 : nineSequentialPossible [8,0,1,3,4,2,6,5,7]=false := by decide +kernel
theorem nineJointBase8_0_3 : nineJointPossible [8,0,1,2,6,5,3,4,7]=false := by decide +kernel
theorem nineAdjacentBase8_0_3 : nineAdjacentPossible [8,0,1,2,6,5,3,4,7]=false := by decide +kernel
theorem nineSequentialBase8_0_3 : nineSequentialPossible [8,0,1,2,6,5,3,4,7]=false := by decide +kernel
theorem nineJointBase8_0_4 : nineJointPossible [8,0,1,2,6,3,5,7,4]=false := by decide +kernel
theorem nineAdjacentBase8_0_4 : nineAdjacentPossible [8,0,1,2,6,3,5,7,4]=false := by decide +kernel
theorem nineSequentialBase8_0_4 : nineSequentialPossible [8,0,1,2,6,3,5,7,4]=false := by decide +kernel
theorem nineJointBase8_0_5 : nineJointPossible [8,0,1,3,4,6,2,7,5]=false := by decide +kernel
theorem nineAdjacentBase8_0_5 : nineAdjacentPossible [8,0,1,3,4,6,2,7,5]=false := by decide +kernel
theorem nineSequentialBase8_0_5 : nineSequentialPossible [8,0,1,3,4,6,2,7,5]=false := by decide +kernel
theorem nineJointBase8_0_6 : nineJointPossible [8,0,2,3,6,7,1,4,5]=false := by decide +kernel
theorem nineAdjacentBase8_0_6 : nineAdjacentPossible [8,0,2,3,6,7,1,4,5]=false := by decide +kernel
theorem nineSequentialBase8_0_6 : nineSequentialPossible [8,0,2,3,6,7,1,4,5]=false := by decide +kernel
theorem nineJointBase8_0_7 : nineJointPossible [8,0,2,3,6,1,7,5,4]=false := by decide +kernel
theorem nineAdjacentBase8_0_7 : nineAdjacentPossible [8,0,2,3,6,1,7,5,4]=false := by decide +kernel
theorem nineSequentialBase8_0_7 : nineSequentialPossible [8,0,2,3,6,1,7,5,4]=false := by decide +kernel
theorem nineJointFlag8_0_0 : nineJointPossible [8,0,1,3,5,4,6,2,7]=true := (nineJointPossible_leaf_perm 8 0 1 3 5 4 6 2 7 1 3 5 (by decide)).trans nineJointBase8_0_0
theorem nineAdjacentFlag8_0_0 : nineAdjacentPossible [8,0,1,3,5,4,6,2,7]=false := (nineAdjacentPossible_leaf_perm 8 0 1 3 5 4 6 2 7 1 3 5 (by decide)).trans nineAdjacentBase8_0_0
theorem nineSequentialFlag8_0_0 : nineSequentialPossible [8,0,1,3,5,4,6,2,7]=false := (nineSequentialPossible_leaf_perm 8 0 1 3 5 4 6 2 7 1 3 5 (by decide)).trans nineSequentialBase8_0_0
theorem nineJointFlag8_0_1 : nineJointPossible [8,0,3,1,5,4,6,2,7]=true := (nineJointPossible_leaf_perm 8 0 3 1 5 4 6 2 7 1 3 5 (by decide)).trans nineJointBase8_0_0
theorem nineAdjacentFlag8_0_1 : nineAdjacentPossible [8,0,3,1,5,4,6,2,7]=false := (nineAdjacentPossible_leaf_perm 8 0 3 1 5 4 6 2 7 1 3 5 (by decide)).trans nineAdjacentBase8_0_0
theorem nineSequentialFlag8_0_1 : nineSequentialPossible [8,0,3,1,5,4,6,2,7]=false := (nineSequentialPossible_leaf_perm 8 0 3 1 5 4 6 2 7 1 3 5 (by decide)).trans nineSequentialBase8_0_0
theorem nineJointFlag8_0_2 : nineJointPossible [8,0,3,5,1,4,6,2,7]=true := (nineJointPossible_leaf_perm 8 0 3 5 1 4 6 2 7 1 3 5 (by decide)).trans nineJointBase8_0_0
theorem nineAdjacentFlag8_0_2 : nineAdjacentPossible [8,0,3,5,1,4,6,2,7]=false := (nineAdjacentPossible_leaf_perm 8 0 3 5 1 4 6 2 7 1 3 5 (by decide)).trans nineAdjacentBase8_0_0
theorem nineSequentialFlag8_0_2 : nineSequentialPossible [8,0,3,5,1,4,6,2,7]=false := (nineSequentialPossible_leaf_perm 8 0 3 5 1 4 6 2 7 1 3 5 (by decide)).trans nineSequentialBase8_0_0
theorem nineJointFlag8_0_3 : nineJointPossible [8,0,1,5,3,4,6,2,7]=true := (nineJointPossible_leaf_perm 8 0 1 5 3 4 6 2 7 1 3 5 (by decide)).trans nineJointBase8_0_0
theorem nineAdjacentFlag8_0_3 : nineAdjacentPossible [8,0,1,5,3,4,6,2,7]=false := (nineAdjacentPossible_leaf_perm 8 0 1 5 3 4 6 2 7 1 3 5 (by decide)).trans nineAdjacentBase8_0_0
theorem nineSequentialFlag8_0_3 : nineSequentialPossible [8,0,1,5,3,4,6,2,7]=false := (nineSequentialPossible_leaf_perm 8 0 1 5 3 4 6 2 7 1 3 5 (by decide)).trans nineSequentialBase8_0_0
theorem nineJointFlag8_0_4 : nineJointPossible [8,0,5,1,3,4,6,2,7]=true := (nineJointPossible_leaf_perm 8 0 5 1 3 4 6 2 7 1 3 5 (by decide)).trans nineJointBase8_0_0
theorem nineAdjacentFlag8_0_4 : nineAdjacentPossible [8,0,5,1,3,4,6,2,7]=false := (nineAdjacentPossible_leaf_perm 8 0 5 1 3 4 6 2 7 1 3 5 (by decide)).trans nineAdjacentBase8_0_0
theorem nineSequentialFlag8_0_4 : nineSequentialPossible [8,0,5,1,3,4,6,2,7]=false := (nineSequentialPossible_leaf_perm 8 0 5 1 3 4 6 2 7 1 3 5 (by decide)).trans nineSequentialBase8_0_0
theorem nineJointFlag8_0_5 : nineJointPossible [8,0,5,3,1,4,6,2,7]=true := (nineJointPossible_leaf_perm 8 0 5 3 1 4 6 2 7 1 3 5 (by decide)).trans nineJointBase8_0_0
theorem nineAdjacentFlag8_0_5 : nineAdjacentPossible [8,0,5,3,1,4,6,2,7]=false := (nineAdjacentPossible_leaf_perm 8 0 5 3 1 4 6 2 7 1 3 5 (by decide)).trans nineAdjacentBase8_0_0
theorem nineSequentialFlag8_0_5 : nineSequentialPossible [8,0,5,3,1,4,6,2,7]=false := (nineSequentialPossible_leaf_perm 8 0 5 3 1 4 6 2 7 1 3 5 (by decide)).trans nineSequentialBase8_0_0
theorem nineJointFlag8_0_6 : nineJointPossible [8,0,1,3,5,6,4,7,2]=false := (nineJointPossible_leaf_perm 8 0 1 3 5 6 4 7 2 1 3 5 (by decide)).trans nineJointBase8_0_1
theorem nineAdjacentFlag8_0_6 : nineAdjacentPossible [8,0,1,3,5,6,4,7,2]=false := (nineAdjacentPossible_leaf_perm 8 0 1 3 5 6 4 7 2 1 3 5 (by decide)).trans nineAdjacentBase8_0_1
theorem nineSequentialFlag8_0_6 : nineSequentialPossible [8,0,1,3,5,6,4,7,2]=false := (nineSequentialPossible_leaf_perm 8 0 1 3 5 6 4 7 2 1 3 5 (by decide)).trans nineSequentialBase8_0_1
theorem nineJointFlag8_0_7 : nineJointPossible [8,0,3,1,5,6,4,7,2]=false := (nineJointPossible_leaf_perm 8 0 3 1 5 6 4 7 2 1 3 5 (by decide)).trans nineJointBase8_0_1
theorem nineAdjacentFlag8_0_7 : nineAdjacentPossible [8,0,3,1,5,6,4,7,2]=false := (nineAdjacentPossible_leaf_perm 8 0 3 1 5 6 4 7 2 1 3 5 (by decide)).trans nineAdjacentBase8_0_1
theorem nineSequentialFlag8_0_7 : nineSequentialPossible [8,0,3,1,5,6,4,7,2]=false := (nineSequentialPossible_leaf_perm 8 0 3 1 5 6 4 7 2 1 3 5 (by decide)).trans nineSequentialBase8_0_1
theorem nineJointFlag8_0_8 : nineJointPossible [8,0,3,5,1,6,4,7,2]=false := (nineJointPossible_leaf_perm 8 0 3 5 1 6 4 7 2 1 3 5 (by decide)).trans nineJointBase8_0_1
theorem nineAdjacentFlag8_0_8 : nineAdjacentPossible [8,0,3,5,1,6,4,7,2]=false := (nineAdjacentPossible_leaf_perm 8 0 3 5 1 6 4 7 2 1 3 5 (by decide)).trans nineAdjacentBase8_0_1
theorem nineSequentialFlag8_0_8 : nineSequentialPossible [8,0,3,5,1,6,4,7,2]=false := (nineSequentialPossible_leaf_perm 8 0 3 5 1 6 4 7 2 1 3 5 (by decide)).trans nineSequentialBase8_0_1
theorem nineJointFlag8_0_9 : nineJointPossible [8,0,1,5,3,6,4,7,2]=false := (nineJointPossible_leaf_perm 8 0 1 5 3 6 4 7 2 1 3 5 (by decide)).trans nineJointBase8_0_1
theorem nineAdjacentFlag8_0_9 : nineAdjacentPossible [8,0,1,5,3,6,4,7,2]=false := (nineAdjacentPossible_leaf_perm 8 0 1 5 3 6 4 7 2 1 3 5 (by decide)).trans nineAdjacentBase8_0_1
theorem nineSequentialFlag8_0_9 : nineSequentialPossible [8,0,1,5,3,6,4,7,2]=false := (nineSequentialPossible_leaf_perm 8 0 1 5 3 6 4 7 2 1 3 5 (by decide)).trans nineSequentialBase8_0_1
theorem nineJointFlag8_0_10 : nineJointPossible [8,0,5,1,3,6,4,7,2]=false := (nineJointPossible_leaf_perm 8 0 5 1 3 6 4 7 2 1 3 5 (by decide)).trans nineJointBase8_0_1
theorem nineAdjacentFlag8_0_10 : nineAdjacentPossible [8,0,5,1,3,6,4,7,2]=false := (nineAdjacentPossible_leaf_perm 8 0 5 1 3 6 4 7 2 1 3 5 (by decide)).trans nineAdjacentBase8_0_1
theorem nineSequentialFlag8_0_10 : nineSequentialPossible [8,0,5,1,3,6,4,7,2]=false := (nineSequentialPossible_leaf_perm 8 0 5 1 3 6 4 7 2 1 3 5 (by decide)).trans nineSequentialBase8_0_1
theorem nineJointFlag8_0_11 : nineJointPossible [8,0,5,3,1,6,4,7,2]=false := (nineJointPossible_leaf_perm 8 0 5 3 1 6 4 7 2 1 3 5 (by decide)).trans nineJointBase8_0_1
theorem nineAdjacentFlag8_0_11 : nineAdjacentPossible [8,0,5,3,1,6,4,7,2]=false := (nineAdjacentPossible_leaf_perm 8 0 5 3 1 6 4 7 2 1 3 5 (by decide)).trans nineAdjacentBase8_0_1
theorem nineSequentialFlag8_0_11 : nineSequentialPossible [8,0,5,3,1,6,4,7,2]=false := (nineSequentialPossible_leaf_perm 8 0 5 3 1 6 4 7 2 1 3 5 (by decide)).trans nineSequentialBase8_0_1
theorem nineJointFlag8_0_12 : nineJointPossible [8,0,1,3,4,2,6,5,7]=false := (nineJointPossible_leaf_perm 8 0 1 3 4 2 6 5 7 1 3 4 (by decide)).trans nineJointBase8_0_2
theorem nineAdjacentFlag8_0_12 : nineAdjacentPossible [8,0,1,3,4,2,6,5,7]=false := (nineAdjacentPossible_leaf_perm 8 0 1 3 4 2 6 5 7 1 3 4 (by decide)).trans nineAdjacentBase8_0_2
theorem nineSequentialFlag8_0_12 : nineSequentialPossible [8,0,1,3,4,2,6,5,7]=false := (nineSequentialPossible_leaf_perm 8 0 1 3 4 2 6 5 7 1 3 4 (by decide)).trans nineSequentialBase8_0_2
theorem nineJointFlag8_0_13 : nineJointPossible [8,0,3,1,4,2,6,5,7]=false := (nineJointPossible_leaf_perm 8 0 3 1 4 2 6 5 7 1 3 4 (by decide)).trans nineJointBase8_0_2
theorem nineAdjacentFlag8_0_13 : nineAdjacentPossible [8,0,3,1,4,2,6,5,7]=false := (nineAdjacentPossible_leaf_perm 8 0 3 1 4 2 6 5 7 1 3 4 (by decide)).trans nineAdjacentBase8_0_2
theorem nineSequentialFlag8_0_13 : nineSequentialPossible [8,0,3,1,4,2,6,5,7]=false := (nineSequentialPossible_leaf_perm 8 0 3 1 4 2 6 5 7 1 3 4 (by decide)).trans nineSequentialBase8_0_2
theorem nineJointFlag8_0_14 : nineJointPossible [8,0,3,4,1,2,6,5,7]=false := (nineJointPossible_leaf_perm 8 0 3 4 1 2 6 5 7 1 3 4 (by decide)).trans nineJointBase8_0_2
theorem nineAdjacentFlag8_0_14 : nineAdjacentPossible [8,0,3,4,1,2,6,5,7]=false := (nineAdjacentPossible_leaf_perm 8 0 3 4 1 2 6 5 7 1 3 4 (by decide)).trans nineAdjacentBase8_0_2
theorem nineSequentialFlag8_0_14 : nineSequentialPossible [8,0,3,4,1,2,6,5,7]=false := (nineSequentialPossible_leaf_perm 8 0 3 4 1 2 6 5 7 1 3 4 (by decide)).trans nineSequentialBase8_0_2
theorem nineJointFlag8_0_15 : nineJointPossible [8,0,1,4,3,2,6,5,7]=false := (nineJointPossible_leaf_perm 8 0 1 4 3 2 6 5 7 1 3 4 (by decide)).trans nineJointBase8_0_2
theorem nineAdjacentFlag8_0_15 : nineAdjacentPossible [8,0,1,4,3,2,6,5,7]=false := (nineAdjacentPossible_leaf_perm 8 0 1 4 3 2 6 5 7 1 3 4 (by decide)).trans nineAdjacentBase8_0_2
theorem nineSequentialFlag8_0_15 : nineSequentialPossible [8,0,1,4,3,2,6,5,7]=false := (nineSequentialPossible_leaf_perm 8 0 1 4 3 2 6 5 7 1 3 4 (by decide)).trans nineSequentialBase8_0_2
theorem nineJointFlag8_0_16 : nineJointPossible [8,0,4,1,3,2,6,5,7]=false := (nineJointPossible_leaf_perm 8 0 4 1 3 2 6 5 7 1 3 4 (by decide)).trans nineJointBase8_0_2
theorem nineAdjacentFlag8_0_16 : nineAdjacentPossible [8,0,4,1,3,2,6,5,7]=false := (nineAdjacentPossible_leaf_perm 8 0 4 1 3 2 6 5 7 1 3 4 (by decide)).trans nineAdjacentBase8_0_2
theorem nineSequentialFlag8_0_16 : nineSequentialPossible [8,0,4,1,3,2,6,5,7]=false := (nineSequentialPossible_leaf_perm 8 0 4 1 3 2 6 5 7 1 3 4 (by decide)).trans nineSequentialBase8_0_2
theorem nineJointFlag8_0_17 : nineJointPossible [8,0,4,3,1,2,6,5,7]=false := (nineJointPossible_leaf_perm 8 0 4 3 1 2 6 5 7 1 3 4 (by decide)).trans nineJointBase8_0_2
theorem nineAdjacentFlag8_0_17 : nineAdjacentPossible [8,0,4,3,1,2,6,5,7]=false := (nineAdjacentPossible_leaf_perm 8 0 4 3 1 2 6 5 7 1 3 4 (by decide)).trans nineAdjacentBase8_0_2
theorem nineSequentialFlag8_0_17 : nineSequentialPossible [8,0,4,3,1,2,6,5,7]=false := (nineSequentialPossible_leaf_perm 8 0 4 3 1 2 6 5 7 1 3 4 (by decide)).trans nineSequentialBase8_0_2
theorem nineJointFlag8_0_18 : nineJointPossible [8,0,1,2,6,5,3,4,7]=false := (nineJointPossible_leaf_perm 8 0 1 2 6 5 3 4 7 1 2 6 (by decide)).trans nineJointBase8_0_3
theorem nineAdjacentFlag8_0_18 : nineAdjacentPossible [8,0,1,2,6,5,3,4,7]=false := (nineAdjacentPossible_leaf_perm 8 0 1 2 6 5 3 4 7 1 2 6 (by decide)).trans nineAdjacentBase8_0_3
theorem nineSequentialFlag8_0_18 : nineSequentialPossible [8,0,1,2,6,5,3,4,7]=false := (nineSequentialPossible_leaf_perm 8 0 1 2 6 5 3 4 7 1 2 6 (by decide)).trans nineSequentialBase8_0_3
theorem nineJointFlag8_0_19 : nineJointPossible [8,0,2,1,6,5,3,4,7]=false := (nineJointPossible_leaf_perm 8 0 2 1 6 5 3 4 7 1 2 6 (by decide)).trans nineJointBase8_0_3
theorem nineAdjacentFlag8_0_19 : nineAdjacentPossible [8,0,2,1,6,5,3,4,7]=false := (nineAdjacentPossible_leaf_perm 8 0 2 1 6 5 3 4 7 1 2 6 (by decide)).trans nineAdjacentBase8_0_3
theorem nineSequentialFlag8_0_19 : nineSequentialPossible [8,0,2,1,6,5,3,4,7]=false := (nineSequentialPossible_leaf_perm 8 0 2 1 6 5 3 4 7 1 2 6 (by decide)).trans nineSequentialBase8_0_3
theorem nineJointFlag8_0_20 : nineJointPossible [8,0,2,6,1,5,3,4,7]=false := (nineJointPossible_leaf_perm 8 0 2 6 1 5 3 4 7 1 2 6 (by decide)).trans nineJointBase8_0_3
theorem nineAdjacentFlag8_0_20 : nineAdjacentPossible [8,0,2,6,1,5,3,4,7]=false := (nineAdjacentPossible_leaf_perm 8 0 2 6 1 5 3 4 7 1 2 6 (by decide)).trans nineAdjacentBase8_0_3
theorem nineSequentialFlag8_0_20 : nineSequentialPossible [8,0,2,6,1,5,3,4,7]=false := (nineSequentialPossible_leaf_perm 8 0 2 6 1 5 3 4 7 1 2 6 (by decide)).trans nineSequentialBase8_0_3
theorem nineJointFlag8_0_21 : nineJointPossible [8,0,1,6,2,5,3,4,7]=false := (nineJointPossible_leaf_perm 8 0 1 6 2 5 3 4 7 1 2 6 (by decide)).trans nineJointBase8_0_3
theorem nineAdjacentFlag8_0_21 : nineAdjacentPossible [8,0,1,6,2,5,3,4,7]=false := (nineAdjacentPossible_leaf_perm 8 0 1 6 2 5 3 4 7 1 2 6 (by decide)).trans nineAdjacentBase8_0_3
theorem nineSequentialFlag8_0_21 : nineSequentialPossible [8,0,1,6,2,5,3,4,7]=false := (nineSequentialPossible_leaf_perm 8 0 1 6 2 5 3 4 7 1 2 6 (by decide)).trans nineSequentialBase8_0_3
theorem nineJointFlag8_0_22 : nineJointPossible [8,0,6,1,2,5,3,4,7]=false := (nineJointPossible_leaf_perm 8 0 6 1 2 5 3 4 7 1 2 6 (by decide)).trans nineJointBase8_0_3
theorem nineAdjacentFlag8_0_22 : nineAdjacentPossible [8,0,6,1,2,5,3,4,7]=false := (nineAdjacentPossible_leaf_perm 8 0 6 1 2 5 3 4 7 1 2 6 (by decide)).trans nineAdjacentBase8_0_3
theorem nineSequentialFlag8_0_22 : nineSequentialPossible [8,0,6,1,2,5,3,4,7]=false := (nineSequentialPossible_leaf_perm 8 0 6 1 2 5 3 4 7 1 2 6 (by decide)).trans nineSequentialBase8_0_3
theorem nineJointFlag8_0_23 : nineJointPossible [8,0,6,2,1,5,3,4,7]=false := (nineJointPossible_leaf_perm 8 0 6 2 1 5 3 4 7 1 2 6 (by decide)).trans nineJointBase8_0_3
theorem nineAdjacentFlag8_0_23 : nineAdjacentPossible [8,0,6,2,1,5,3,4,7]=false := (nineAdjacentPossible_leaf_perm 8 0 6 2 1 5 3 4 7 1 2 6 (by decide)).trans nineAdjacentBase8_0_3
theorem nineSequentialFlag8_0_23 : nineSequentialPossible [8,0,6,2,1,5,3,4,7]=false := (nineSequentialPossible_leaf_perm 8 0 6 2 1 5 3 4 7 1 2 6 (by decide)).trans nineSequentialBase8_0_3
theorem nineJointFlag8_0_24 : nineJointPossible [8,0,1,2,6,3,5,7,4]=false := (nineJointPossible_leaf_perm 8 0 1 2 6 3 5 7 4 1 2 6 (by decide)).trans nineJointBase8_0_4
theorem nineAdjacentFlag8_0_24 : nineAdjacentPossible [8,0,1,2,6,3,5,7,4]=false := (nineAdjacentPossible_leaf_perm 8 0 1 2 6 3 5 7 4 1 2 6 (by decide)).trans nineAdjacentBase8_0_4
theorem nineSequentialFlag8_0_24 : nineSequentialPossible [8,0,1,2,6,3,5,7,4]=false := (nineSequentialPossible_leaf_perm 8 0 1 2 6 3 5 7 4 1 2 6 (by decide)).trans nineSequentialBase8_0_4
theorem nineJointFlag8_0_25 : nineJointPossible [8,0,2,1,6,3,5,7,4]=false := (nineJointPossible_leaf_perm 8 0 2 1 6 3 5 7 4 1 2 6 (by decide)).trans nineJointBase8_0_4
theorem nineAdjacentFlag8_0_25 : nineAdjacentPossible [8,0,2,1,6,3,5,7,4]=false := (nineAdjacentPossible_leaf_perm 8 0 2 1 6 3 5 7 4 1 2 6 (by decide)).trans nineAdjacentBase8_0_4
theorem nineSequentialFlag8_0_25 : nineSequentialPossible [8,0,2,1,6,3,5,7,4]=false := (nineSequentialPossible_leaf_perm 8 0 2 1 6 3 5 7 4 1 2 6 (by decide)).trans nineSequentialBase8_0_4
theorem nineJointFlag8_0_26 : nineJointPossible [8,0,2,6,1,3,5,7,4]=false := (nineJointPossible_leaf_perm 8 0 2 6 1 3 5 7 4 1 2 6 (by decide)).trans nineJointBase8_0_4
theorem nineAdjacentFlag8_0_26 : nineAdjacentPossible [8,0,2,6,1,3,5,7,4]=false := (nineAdjacentPossible_leaf_perm 8 0 2 6 1 3 5 7 4 1 2 6 (by decide)).trans nineAdjacentBase8_0_4
theorem nineSequentialFlag8_0_26 : nineSequentialPossible [8,0,2,6,1,3,5,7,4]=false := (nineSequentialPossible_leaf_perm 8 0 2 6 1 3 5 7 4 1 2 6 (by decide)).trans nineSequentialBase8_0_4
theorem nineJointFlag8_0_27 : nineJointPossible [8,0,1,6,2,3,5,7,4]=false := (nineJointPossible_leaf_perm 8 0 1 6 2 3 5 7 4 1 2 6 (by decide)).trans nineJointBase8_0_4
theorem nineAdjacentFlag8_0_27 : nineAdjacentPossible [8,0,1,6,2,3,5,7,4]=false := (nineAdjacentPossible_leaf_perm 8 0 1 6 2 3 5 7 4 1 2 6 (by decide)).trans nineAdjacentBase8_0_4
theorem nineSequentialFlag8_0_27 : nineSequentialPossible [8,0,1,6,2,3,5,7,4]=false := (nineSequentialPossible_leaf_perm 8 0 1 6 2 3 5 7 4 1 2 6 (by decide)).trans nineSequentialBase8_0_4
theorem nineJointFlag8_0_28 : nineJointPossible [8,0,6,1,2,3,5,7,4]=false := (nineJointPossible_leaf_perm 8 0 6 1 2 3 5 7 4 1 2 6 (by decide)).trans nineJointBase8_0_4
theorem nineAdjacentFlag8_0_28 : nineAdjacentPossible [8,0,6,1,2,3,5,7,4]=false := (nineAdjacentPossible_leaf_perm 8 0 6 1 2 3 5 7 4 1 2 6 (by decide)).trans nineAdjacentBase8_0_4
theorem nineSequentialFlag8_0_28 : nineSequentialPossible [8,0,6,1,2,3,5,7,4]=false := (nineSequentialPossible_leaf_perm 8 0 6 1 2 3 5 7 4 1 2 6 (by decide)).trans nineSequentialBase8_0_4
theorem nineJointFlag8_0_29 : nineJointPossible [8,0,6,2,1,3,5,7,4]=false := (nineJointPossible_leaf_perm 8 0 6 2 1 3 5 7 4 1 2 6 (by decide)).trans nineJointBase8_0_4
theorem nineAdjacentFlag8_0_29 : nineAdjacentPossible [8,0,6,2,1,3,5,7,4]=false := (nineAdjacentPossible_leaf_perm 8 0 6 2 1 3 5 7 4 1 2 6 (by decide)).trans nineAdjacentBase8_0_4
theorem nineSequentialFlag8_0_29 : nineSequentialPossible [8,0,6,2,1,3,5,7,4]=false := (nineSequentialPossible_leaf_perm 8 0 6 2 1 3 5 7 4 1 2 6 (by decide)).trans nineSequentialBase8_0_4
theorem nineJointFlag8_0_30 : nineJointPossible [8,0,1,3,4,6,2,7,5]=false := (nineJointPossible_leaf_perm 8 0 1 3 4 6 2 7 5 1 3 4 (by decide)).trans nineJointBase8_0_5
theorem nineAdjacentFlag8_0_30 : nineAdjacentPossible [8,0,1,3,4,6,2,7,5]=false := (nineAdjacentPossible_leaf_perm 8 0 1 3 4 6 2 7 5 1 3 4 (by decide)).trans nineAdjacentBase8_0_5
theorem nineSequentialFlag8_0_30 : nineSequentialPossible [8,0,1,3,4,6,2,7,5]=false := (nineSequentialPossible_leaf_perm 8 0 1 3 4 6 2 7 5 1 3 4 (by decide)).trans nineSequentialBase8_0_5
theorem nineJointFlag8_0_31 : nineJointPossible [8,0,3,1,4,6,2,7,5]=false := (nineJointPossible_leaf_perm 8 0 3 1 4 6 2 7 5 1 3 4 (by decide)).trans nineJointBase8_0_5
theorem nineAdjacentFlag8_0_31 : nineAdjacentPossible [8,0,3,1,4,6,2,7,5]=false := (nineAdjacentPossible_leaf_perm 8 0 3 1 4 6 2 7 5 1 3 4 (by decide)).trans nineAdjacentBase8_0_5
theorem nineSequentialFlag8_0_31 : nineSequentialPossible [8,0,3,1,4,6,2,7,5]=false := (nineSequentialPossible_leaf_perm 8 0 3 1 4 6 2 7 5 1 3 4 (by decide)).trans nineSequentialBase8_0_5
theorem nineJointFlag8_0_32 : nineJointPossible [8,0,3,4,1,6,2,7,5]=false := (nineJointPossible_leaf_perm 8 0 3 4 1 6 2 7 5 1 3 4 (by decide)).trans nineJointBase8_0_5
theorem nineAdjacentFlag8_0_32 : nineAdjacentPossible [8,0,3,4,1,6,2,7,5]=false := (nineAdjacentPossible_leaf_perm 8 0 3 4 1 6 2 7 5 1 3 4 (by decide)).trans nineAdjacentBase8_0_5
theorem nineSequentialFlag8_0_32 : nineSequentialPossible [8,0,3,4,1,6,2,7,5]=false := (nineSequentialPossible_leaf_perm 8 0 3 4 1 6 2 7 5 1 3 4 (by decide)).trans nineSequentialBase8_0_5
theorem nineJointFlag8_0_33 : nineJointPossible [8,0,1,4,3,6,2,7,5]=false := (nineJointPossible_leaf_perm 8 0 1 4 3 6 2 7 5 1 3 4 (by decide)).trans nineJointBase8_0_5
theorem nineAdjacentFlag8_0_33 : nineAdjacentPossible [8,0,1,4,3,6,2,7,5]=false := (nineAdjacentPossible_leaf_perm 8 0 1 4 3 6 2 7 5 1 3 4 (by decide)).trans nineAdjacentBase8_0_5
theorem nineSequentialFlag8_0_33 : nineSequentialPossible [8,0,1,4,3,6,2,7,5]=false := (nineSequentialPossible_leaf_perm 8 0 1 4 3 6 2 7 5 1 3 4 (by decide)).trans nineSequentialBase8_0_5
theorem nineJointFlag8_0_34 : nineJointPossible [8,0,4,1,3,6,2,7,5]=false := (nineJointPossible_leaf_perm 8 0 4 1 3 6 2 7 5 1 3 4 (by decide)).trans nineJointBase8_0_5
theorem nineAdjacentFlag8_0_34 : nineAdjacentPossible [8,0,4,1,3,6,2,7,5]=false := (nineAdjacentPossible_leaf_perm 8 0 4 1 3 6 2 7 5 1 3 4 (by decide)).trans nineAdjacentBase8_0_5
theorem nineSequentialFlag8_0_34 : nineSequentialPossible [8,0,4,1,3,6,2,7,5]=false := (nineSequentialPossible_leaf_perm 8 0 4 1 3 6 2 7 5 1 3 4 (by decide)).trans nineSequentialBase8_0_5
theorem nineJointFlag8_0_35 : nineJointPossible [8,0,4,3,1,6,2,7,5]=false := (nineJointPossible_leaf_perm 8 0 4 3 1 6 2 7 5 1 3 4 (by decide)).trans nineJointBase8_0_5
theorem nineAdjacentFlag8_0_35 : nineAdjacentPossible [8,0,4,3,1,6,2,7,5]=false := (nineAdjacentPossible_leaf_perm 8 0 4 3 1 6 2 7 5 1 3 4 (by decide)).trans nineAdjacentBase8_0_5
theorem nineSequentialFlag8_0_35 : nineSequentialPossible [8,0,4,3,1,6,2,7,5]=false := (nineSequentialPossible_leaf_perm 8 0 4 3 1 6 2 7 5 1 3 4 (by decide)).trans nineSequentialBase8_0_5
theorem nineJointFlag8_0_36 : nineJointPossible [8,0,2,3,6,7,1,4,5]=false := (nineJointPossible_leaf_perm 8 0 2 3 6 7 1 4 5 2 3 6 (by decide)).trans nineJointBase8_0_6
theorem nineAdjacentFlag8_0_36 : nineAdjacentPossible [8,0,2,3,6,7,1,4,5]=false := (nineAdjacentPossible_leaf_perm 8 0 2 3 6 7 1 4 5 2 3 6 (by decide)).trans nineAdjacentBase8_0_6
theorem nineSequentialFlag8_0_36 : nineSequentialPossible [8,0,2,3,6,7,1,4,5]=false := (nineSequentialPossible_leaf_perm 8 0 2 3 6 7 1 4 5 2 3 6 (by decide)).trans nineSequentialBase8_0_6
theorem nineJointFlag8_0_37 : nineJointPossible [8,0,3,2,6,7,1,4,5]=false := (nineJointPossible_leaf_perm 8 0 3 2 6 7 1 4 5 2 3 6 (by decide)).trans nineJointBase8_0_6
theorem nineAdjacentFlag8_0_37 : nineAdjacentPossible [8,0,3,2,6,7,1,4,5]=false := (nineAdjacentPossible_leaf_perm 8 0 3 2 6 7 1 4 5 2 3 6 (by decide)).trans nineAdjacentBase8_0_6
theorem nineSequentialFlag8_0_37 : nineSequentialPossible [8,0,3,2,6,7,1,4,5]=false := (nineSequentialPossible_leaf_perm 8 0 3 2 6 7 1 4 5 2 3 6 (by decide)).trans nineSequentialBase8_0_6
theorem nineJointFlag8_0_38 : nineJointPossible [8,0,3,6,2,7,1,4,5]=false := (nineJointPossible_leaf_perm 8 0 3 6 2 7 1 4 5 2 3 6 (by decide)).trans nineJointBase8_0_6
theorem nineAdjacentFlag8_0_38 : nineAdjacentPossible [8,0,3,6,2,7,1,4,5]=false := (nineAdjacentPossible_leaf_perm 8 0 3 6 2 7 1 4 5 2 3 6 (by decide)).trans nineAdjacentBase8_0_6
theorem nineSequentialFlag8_0_38 : nineSequentialPossible [8,0,3,6,2,7,1,4,5]=false := (nineSequentialPossible_leaf_perm 8 0 3 6 2 7 1 4 5 2 3 6 (by decide)).trans nineSequentialBase8_0_6
theorem nineJointFlag8_0_39 : nineJointPossible [8,0,2,6,3,7,1,4,5]=false := (nineJointPossible_leaf_perm 8 0 2 6 3 7 1 4 5 2 3 6 (by decide)).trans nineJointBase8_0_6
theorem nineAdjacentFlag8_0_39 : nineAdjacentPossible [8,0,2,6,3,7,1,4,5]=false := (nineAdjacentPossible_leaf_perm 8 0 2 6 3 7 1 4 5 2 3 6 (by decide)).trans nineAdjacentBase8_0_6
theorem nineSequentialFlag8_0_39 : nineSequentialPossible [8,0,2,6,3,7,1,4,5]=false := (nineSequentialPossible_leaf_perm 8 0 2 6 3 7 1 4 5 2 3 6 (by decide)).trans nineSequentialBase8_0_6
theorem nineJointFlag8_0_40 : nineJointPossible [8,0,6,2,3,7,1,4,5]=false := (nineJointPossible_leaf_perm 8 0 6 2 3 7 1 4 5 2 3 6 (by decide)).trans nineJointBase8_0_6
theorem nineAdjacentFlag8_0_40 : nineAdjacentPossible [8,0,6,2,3,7,1,4,5]=false := (nineAdjacentPossible_leaf_perm 8 0 6 2 3 7 1 4 5 2 3 6 (by decide)).trans nineAdjacentBase8_0_6
theorem nineSequentialFlag8_0_40 : nineSequentialPossible [8,0,6,2,3,7,1,4,5]=false := (nineSequentialPossible_leaf_perm 8 0 6 2 3 7 1 4 5 2 3 6 (by decide)).trans nineSequentialBase8_0_6
theorem nineJointFlag8_0_41 : nineJointPossible [8,0,6,3,2,7,1,4,5]=false := (nineJointPossible_leaf_perm 8 0 6 3 2 7 1 4 5 2 3 6 (by decide)).trans nineJointBase8_0_6
theorem nineAdjacentFlag8_0_41 : nineAdjacentPossible [8,0,6,3,2,7,1,4,5]=false := (nineAdjacentPossible_leaf_perm 8 0 6 3 2 7 1 4 5 2 3 6 (by decide)).trans nineAdjacentBase8_0_6
theorem nineSequentialFlag8_0_41 : nineSequentialPossible [8,0,6,3,2,7,1,4,5]=false := (nineSequentialPossible_leaf_perm 8 0 6 3 2 7 1 4 5 2 3 6 (by decide)).trans nineSequentialBase8_0_6
theorem nineJointFlag8_0_42 : nineJointPossible [8,0,2,3,6,1,7,5,4]=false := (nineJointPossible_leaf_perm 8 0 2 3 6 1 7 5 4 2 3 6 (by decide)).trans nineJointBase8_0_7
theorem nineAdjacentFlag8_0_42 : nineAdjacentPossible [8,0,2,3,6,1,7,5,4]=false := (nineAdjacentPossible_leaf_perm 8 0 2 3 6 1 7 5 4 2 3 6 (by decide)).trans nineAdjacentBase8_0_7
theorem nineSequentialFlag8_0_42 : nineSequentialPossible [8,0,2,3,6,1,7,5,4]=false := (nineSequentialPossible_leaf_perm 8 0 2 3 6 1 7 5 4 2 3 6 (by decide)).trans nineSequentialBase8_0_7
theorem nineJointFlag8_0_43 : nineJointPossible [8,0,3,2,6,1,7,5,4]=false := (nineJointPossible_leaf_perm 8 0 3 2 6 1 7 5 4 2 3 6 (by decide)).trans nineJointBase8_0_7
theorem nineAdjacentFlag8_0_43 : nineAdjacentPossible [8,0,3,2,6,1,7,5,4]=false := (nineAdjacentPossible_leaf_perm 8 0 3 2 6 1 7 5 4 2 3 6 (by decide)).trans nineAdjacentBase8_0_7
theorem nineSequentialFlag8_0_43 : nineSequentialPossible [8,0,3,2,6,1,7,5,4]=false := (nineSequentialPossible_leaf_perm 8 0 3 2 6 1 7 5 4 2 3 6 (by decide)).trans nineSequentialBase8_0_7
theorem nineJointFlag8_0_44 : nineJointPossible [8,0,3,6,2,1,7,5,4]=false := (nineJointPossible_leaf_perm 8 0 3 6 2 1 7 5 4 2 3 6 (by decide)).trans nineJointBase8_0_7
theorem nineAdjacentFlag8_0_44 : nineAdjacentPossible [8,0,3,6,2,1,7,5,4]=false := (nineAdjacentPossible_leaf_perm 8 0 3 6 2 1 7 5 4 2 3 6 (by decide)).trans nineAdjacentBase8_0_7
theorem nineSequentialFlag8_0_44 : nineSequentialPossible [8,0,3,6,2,1,7,5,4]=false := (nineSequentialPossible_leaf_perm 8 0 3 6 2 1 7 5 4 2 3 6 (by decide)).trans nineSequentialBase8_0_7
theorem nineJointFlag8_0_45 : nineJointPossible [8,0,2,6,3,1,7,5,4]=false := (nineJointPossible_leaf_perm 8 0 2 6 3 1 7 5 4 2 3 6 (by decide)).trans nineJointBase8_0_7
theorem nineAdjacentFlag8_0_45 : nineAdjacentPossible [8,0,2,6,3,1,7,5,4]=false := (nineAdjacentPossible_leaf_perm 8 0 2 6 3 1 7 5 4 2 3 6 (by decide)).trans nineAdjacentBase8_0_7
theorem nineSequentialFlag8_0_45 : nineSequentialPossible [8,0,2,6,3,1,7,5,4]=false := (nineSequentialPossible_leaf_perm 8 0 2 6 3 1 7 5 4 2 3 6 (by decide)).trans nineSequentialBase8_0_7
theorem nineJointFlag8_0_46 : nineJointPossible [8,0,6,2,3,1,7,5,4]=false := (nineJointPossible_leaf_perm 8 0 6 2 3 1 7 5 4 2 3 6 (by decide)).trans nineJointBase8_0_7
theorem nineAdjacentFlag8_0_46 : nineAdjacentPossible [8,0,6,2,3,1,7,5,4]=false := (nineAdjacentPossible_leaf_perm 8 0 6 2 3 1 7 5 4 2 3 6 (by decide)).trans nineAdjacentBase8_0_7
theorem nineSequentialFlag8_0_46 : nineSequentialPossible [8,0,6,2,3,1,7,5,4]=false := (nineSequentialPossible_leaf_perm 8 0 6 2 3 1 7 5 4 2 3 6 (by decide)).trans nineSequentialBase8_0_7
theorem nineJointFlag8_0_47 : nineJointPossible [8,0,6,3,2,1,7,5,4]=false := (nineJointPossible_leaf_perm 8 0 6 3 2 1 7 5 4 2 3 6 (by decide)).trans nineJointBase8_0_7
theorem nineAdjacentFlag8_0_47 : nineAdjacentPossible [8,0,6,3,2,1,7,5,4]=false := (nineAdjacentPossible_leaf_perm 8 0 6 3 2 1 7 5 4 2 3 6 (by decide)).trans nineAdjacentBase8_0_7
theorem nineSequentialFlag8_0_47 : nineSequentialPossible [8,0,6,3,2,1,7,5,4]=false := (nineSequentialPossible_leaf_perm 8 0 6 3 2 1 7 5 4 2 3 6 (by decide)).trans nineSequentialBase8_0_7

end ExactPath.TipGap.Finite
