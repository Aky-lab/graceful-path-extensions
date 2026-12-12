import ExactPath.TipGapNinePair82
import ExactPath.TipGapNineMoveFastCheck
import ExactPath.TipGapNineTwinSymmetry

namespace ExactPath.TipGap.Finite
set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option Elab.async false

theorem nineJointBase8_2_0 : nineJointPossible [8,2,0,1,3,6,4,5,7]=true := by decide +kernel
theorem nineAdjacentBase8_2_0 : nineAdjacentPossible [8,2,0,1,3,6,4,5,7]=false := by decide +kernel
theorem nineSequentialBase8_2_0 : nineSequentialPossible [8,2,0,1,3,6,4,5,7]=false := by decide +kernel
theorem nineJointBase8_2_1 : nineJointPossible [8,2,0,1,6,5,7,4,3]=false := by decide +kernel
theorem nineAdjacentBase8_2_1 : nineAdjacentPossible [8,2,0,1,6,5,7,4,3]=false := by decide +kernel
theorem nineSequentialBase8_2_1 : nineSequentialPossible [8,2,0,1,6,5,7,4,3]=false := by decide +kernel
theorem nineJointBase8_2_2 : nineJointPossible [8,2,0,1,3,4,6,7,5]=false := by decide +kernel
theorem nineAdjacentBase8_2_2 : nineAdjacentPossible [8,2,0,1,3,4,6,7,5]=false := by decide +kernel
theorem nineSequentialBase8_2_2 : nineSequentialPossible [8,2,0,1,3,4,6,7,5]=false := by decide +kernel
theorem nineJointBase8_2_3 : nineJointPossible [8,2,0,1,6,7,5,3,4]=false := by decide +kernel
theorem nineAdjacentBase8_2_3 : nineAdjacentPossible [8,2,0,1,6,7,5,3,4]=false := by decide +kernel
theorem nineSequentialBase8_2_3 : nineSequentialPossible [8,2,0,1,6,7,5,3,4]=false := by decide +kernel
theorem nineJointBase8_2_4 : nineJointPossible [8,2,0,1,4,5,7,3,6]=false := by decide +kernel
theorem nineAdjacentBase8_2_4 : nineAdjacentPossible [8,2,0,1,4,5,7,3,6]=false := by decide +kernel
theorem nineSequentialBase8_2_4 : nineSequentialPossible [8,2,0,1,4,5,7,3,6]=false := by decide +kernel
theorem nineJointBase8_2_5 : nineJointPossible [8,2,0,1,4,7,3,5,6]=false := by decide +kernel
theorem nineAdjacentBase8_2_5 : nineAdjacentPossible [8,2,0,1,4,7,3,5,6]=false := by decide +kernel
theorem nineSequentialBase8_2_5 : nineSequentialPossible [8,2,0,1,4,7,3,5,6]=false := by decide +kernel
theorem nineJointBase8_2_6 : nineJointPossible [8,2,0,1,4,7,5,6,3]=false := by decide +kernel
theorem nineAdjacentBase8_2_6 : nineAdjacentPossible [8,2,0,1,4,7,5,6,3]=false := by decide +kernel
theorem nineSequentialBase8_2_6 : nineSequentialPossible [8,2,0,1,4,7,5,6,3]=false := by decide +kernel
theorem nineJointBase8_2_7 : nineJointPossible [8,2,0,1,4,3,7,6,5]=false := by decide +kernel
theorem nineAdjacentBase8_2_7 : nineAdjacentPossible [8,2,0,1,4,3,7,6,5]=false := by decide +kernel
theorem nineSequentialBase8_2_7 : nineSequentialPossible [8,2,0,1,4,3,7,6,5]=false := by decide +kernel
theorem nineJointFlag8_2_0 : nineJointPossible [8,2,0,1,3,6,4,5,7]=true := (nineJointPossible_leaf_perm 8 2 0 1 3 6 4 5 7 0 1 3 (by decide)).trans nineJointBase8_2_0
theorem nineAdjacentFlag8_2_0 : nineAdjacentPossible [8,2,0,1,3,6,4,5,7]=false := (nineAdjacentPossible_leaf_perm 8 2 0 1 3 6 4 5 7 0 1 3 (by decide)).trans nineAdjacentBase8_2_0
theorem nineSequentialFlag8_2_0 : nineSequentialPossible [8,2,0,1,3,6,4,5,7]=false := (nineSequentialPossible_leaf_perm 8 2 0 1 3 6 4 5 7 0 1 3 (by decide)).trans nineSequentialBase8_2_0
theorem nineJointFlag8_2_1 : nineJointPossible [8,2,1,0,3,6,4,5,7]=true := (nineJointPossible_leaf_perm 8 2 1 0 3 6 4 5 7 0 1 3 (by decide)).trans nineJointBase8_2_0
theorem nineAdjacentFlag8_2_1 : nineAdjacentPossible [8,2,1,0,3,6,4,5,7]=false := (nineAdjacentPossible_leaf_perm 8 2 1 0 3 6 4 5 7 0 1 3 (by decide)).trans nineAdjacentBase8_2_0
theorem nineSequentialFlag8_2_1 : nineSequentialPossible [8,2,1,0,3,6,4,5,7]=false := (nineSequentialPossible_leaf_perm 8 2 1 0 3 6 4 5 7 0 1 3 (by decide)).trans nineSequentialBase8_2_0
theorem nineJointFlag8_2_2 : nineJointPossible [8,2,1,3,0,6,4,5,7]=true := (nineJointPossible_leaf_perm 8 2 1 3 0 6 4 5 7 0 1 3 (by decide)).trans nineJointBase8_2_0
theorem nineAdjacentFlag8_2_2 : nineAdjacentPossible [8,2,1,3,0,6,4,5,7]=false := (nineAdjacentPossible_leaf_perm 8 2 1 3 0 6 4 5 7 0 1 3 (by decide)).trans nineAdjacentBase8_2_0
theorem nineSequentialFlag8_2_2 : nineSequentialPossible [8,2,1,3,0,6,4,5,7]=false := (nineSequentialPossible_leaf_perm 8 2 1 3 0 6 4 5 7 0 1 3 (by decide)).trans nineSequentialBase8_2_0
theorem nineJointFlag8_2_3 : nineJointPossible [8,2,0,3,1,6,4,5,7]=true := (nineJointPossible_leaf_perm 8 2 0 3 1 6 4 5 7 0 1 3 (by decide)).trans nineJointBase8_2_0
theorem nineAdjacentFlag8_2_3 : nineAdjacentPossible [8,2,0,3,1,6,4,5,7]=false := (nineAdjacentPossible_leaf_perm 8 2 0 3 1 6 4 5 7 0 1 3 (by decide)).trans nineAdjacentBase8_2_0
theorem nineSequentialFlag8_2_3 : nineSequentialPossible [8,2,0,3,1,6,4,5,7]=false := (nineSequentialPossible_leaf_perm 8 2 0 3 1 6 4 5 7 0 1 3 (by decide)).trans nineSequentialBase8_2_0
theorem nineJointFlag8_2_4 : nineJointPossible [8,2,3,0,1,6,4,5,7]=true := (nineJointPossible_leaf_perm 8 2 3 0 1 6 4 5 7 0 1 3 (by decide)).trans nineJointBase8_2_0
theorem nineAdjacentFlag8_2_4 : nineAdjacentPossible [8,2,3,0,1,6,4,5,7]=false := (nineAdjacentPossible_leaf_perm 8 2 3 0 1 6 4 5 7 0 1 3 (by decide)).trans nineAdjacentBase8_2_0
theorem nineSequentialFlag8_2_4 : nineSequentialPossible [8,2,3,0,1,6,4,5,7]=false := (nineSequentialPossible_leaf_perm 8 2 3 0 1 6 4 5 7 0 1 3 (by decide)).trans nineSequentialBase8_2_0
theorem nineJointFlag8_2_5 : nineJointPossible [8,2,3,1,0,6,4,5,7]=true := (nineJointPossible_leaf_perm 8 2 3 1 0 6 4 5 7 0 1 3 (by decide)).trans nineJointBase8_2_0
theorem nineAdjacentFlag8_2_5 : nineAdjacentPossible [8,2,3,1,0,6,4,5,7]=false := (nineAdjacentPossible_leaf_perm 8 2 3 1 0 6 4 5 7 0 1 3 (by decide)).trans nineAdjacentBase8_2_0
theorem nineSequentialFlag8_2_5 : nineSequentialPossible [8,2,3,1,0,6,4,5,7]=false := (nineSequentialPossible_leaf_perm 8 2 3 1 0 6 4 5 7 0 1 3 (by decide)).trans nineSequentialBase8_2_0
theorem nineJointFlag8_2_6 : nineJointPossible [8,2,0,1,6,5,7,4,3]=false := (nineJointPossible_leaf_perm 8 2 0 1 6 5 7 4 3 0 1 6 (by decide)).trans nineJointBase8_2_1
theorem nineAdjacentFlag8_2_6 : nineAdjacentPossible [8,2,0,1,6,5,7,4,3]=false := (nineAdjacentPossible_leaf_perm 8 2 0 1 6 5 7 4 3 0 1 6 (by decide)).trans nineAdjacentBase8_2_1
theorem nineSequentialFlag8_2_6 : nineSequentialPossible [8,2,0,1,6,5,7,4,3]=false := (nineSequentialPossible_leaf_perm 8 2 0 1 6 5 7 4 3 0 1 6 (by decide)).trans nineSequentialBase8_2_1
theorem nineJointFlag8_2_7 : nineJointPossible [8,2,1,0,6,5,7,4,3]=false := (nineJointPossible_leaf_perm 8 2 1 0 6 5 7 4 3 0 1 6 (by decide)).trans nineJointBase8_2_1
theorem nineAdjacentFlag8_2_7 : nineAdjacentPossible [8,2,1,0,6,5,7,4,3]=false := (nineAdjacentPossible_leaf_perm 8 2 1 0 6 5 7 4 3 0 1 6 (by decide)).trans nineAdjacentBase8_2_1
theorem nineSequentialFlag8_2_7 : nineSequentialPossible [8,2,1,0,6,5,7,4,3]=false := (nineSequentialPossible_leaf_perm 8 2 1 0 6 5 7 4 3 0 1 6 (by decide)).trans nineSequentialBase8_2_1
theorem nineJointFlag8_2_8 : nineJointPossible [8,2,1,6,0,5,7,4,3]=false := (nineJointPossible_leaf_perm 8 2 1 6 0 5 7 4 3 0 1 6 (by decide)).trans nineJointBase8_2_1
theorem nineAdjacentFlag8_2_8 : nineAdjacentPossible [8,2,1,6,0,5,7,4,3]=false := (nineAdjacentPossible_leaf_perm 8 2 1 6 0 5 7 4 3 0 1 6 (by decide)).trans nineAdjacentBase8_2_1
theorem nineSequentialFlag8_2_8 : nineSequentialPossible [8,2,1,6,0,5,7,4,3]=false := (nineSequentialPossible_leaf_perm 8 2 1 6 0 5 7 4 3 0 1 6 (by decide)).trans nineSequentialBase8_2_1
theorem nineJointFlag8_2_9 : nineJointPossible [8,2,0,6,1,5,7,4,3]=false := (nineJointPossible_leaf_perm 8 2 0 6 1 5 7 4 3 0 1 6 (by decide)).trans nineJointBase8_2_1
theorem nineAdjacentFlag8_2_9 : nineAdjacentPossible [8,2,0,6,1,5,7,4,3]=false := (nineAdjacentPossible_leaf_perm 8 2 0 6 1 5 7 4 3 0 1 6 (by decide)).trans nineAdjacentBase8_2_1
theorem nineSequentialFlag8_2_9 : nineSequentialPossible [8,2,0,6,1,5,7,4,3]=false := (nineSequentialPossible_leaf_perm 8 2 0 6 1 5 7 4 3 0 1 6 (by decide)).trans nineSequentialBase8_2_1
theorem nineJointFlag8_2_10 : nineJointPossible [8,2,6,0,1,5,7,4,3]=false := (nineJointPossible_leaf_perm 8 2 6 0 1 5 7 4 3 0 1 6 (by decide)).trans nineJointBase8_2_1
theorem nineAdjacentFlag8_2_10 : nineAdjacentPossible [8,2,6,0,1,5,7,4,3]=false := (nineAdjacentPossible_leaf_perm 8 2 6 0 1 5 7 4 3 0 1 6 (by decide)).trans nineAdjacentBase8_2_1
theorem nineSequentialFlag8_2_10 : nineSequentialPossible [8,2,6,0,1,5,7,4,3]=false := (nineSequentialPossible_leaf_perm 8 2 6 0 1 5 7 4 3 0 1 6 (by decide)).trans nineSequentialBase8_2_1
theorem nineJointFlag8_2_11 : nineJointPossible [8,2,6,1,0,5,7,4,3]=false := (nineJointPossible_leaf_perm 8 2 6 1 0 5 7 4 3 0 1 6 (by decide)).trans nineJointBase8_2_1
theorem nineAdjacentFlag8_2_11 : nineAdjacentPossible [8,2,6,1,0,5,7,4,3]=false := (nineAdjacentPossible_leaf_perm 8 2 6 1 0 5 7 4 3 0 1 6 (by decide)).trans nineAdjacentBase8_2_1
theorem nineSequentialFlag8_2_11 : nineSequentialPossible [8,2,6,1,0,5,7,4,3]=false := (nineSequentialPossible_leaf_perm 8 2 6 1 0 5 7 4 3 0 1 6 (by decide)).trans nineSequentialBase8_2_1
theorem nineJointFlag8_2_12 : nineJointPossible [8,2,0,1,3,4,6,7,5]=false := (nineJointPossible_leaf_perm 8 2 0 1 3 4 6 7 5 0 1 3 (by decide)).trans nineJointBase8_2_2
theorem nineAdjacentFlag8_2_12 : nineAdjacentPossible [8,2,0,1,3,4,6,7,5]=false := (nineAdjacentPossible_leaf_perm 8 2 0 1 3 4 6 7 5 0 1 3 (by decide)).trans nineAdjacentBase8_2_2
theorem nineSequentialFlag8_2_12 : nineSequentialPossible [8,2,0,1,3,4,6,7,5]=false := (nineSequentialPossible_leaf_perm 8 2 0 1 3 4 6 7 5 0 1 3 (by decide)).trans nineSequentialBase8_2_2
theorem nineJointFlag8_2_13 : nineJointPossible [8,2,1,0,3,4,6,7,5]=false := (nineJointPossible_leaf_perm 8 2 1 0 3 4 6 7 5 0 1 3 (by decide)).trans nineJointBase8_2_2
theorem nineAdjacentFlag8_2_13 : nineAdjacentPossible [8,2,1,0,3,4,6,7,5]=false := (nineAdjacentPossible_leaf_perm 8 2 1 0 3 4 6 7 5 0 1 3 (by decide)).trans nineAdjacentBase8_2_2
theorem nineSequentialFlag8_2_13 : nineSequentialPossible [8,2,1,0,3,4,6,7,5]=false := (nineSequentialPossible_leaf_perm 8 2 1 0 3 4 6 7 5 0 1 3 (by decide)).trans nineSequentialBase8_2_2
theorem nineJointFlag8_2_14 : nineJointPossible [8,2,1,3,0,4,6,7,5]=false := (nineJointPossible_leaf_perm 8 2 1 3 0 4 6 7 5 0 1 3 (by decide)).trans nineJointBase8_2_2
theorem nineAdjacentFlag8_2_14 : nineAdjacentPossible [8,2,1,3,0,4,6,7,5]=false := (nineAdjacentPossible_leaf_perm 8 2 1 3 0 4 6 7 5 0 1 3 (by decide)).trans nineAdjacentBase8_2_2
theorem nineSequentialFlag8_2_14 : nineSequentialPossible [8,2,1,3,0,4,6,7,5]=false := (nineSequentialPossible_leaf_perm 8 2 1 3 0 4 6 7 5 0 1 3 (by decide)).trans nineSequentialBase8_2_2
theorem nineJointFlag8_2_15 : nineJointPossible [8,2,0,3,1,4,6,7,5]=false := (nineJointPossible_leaf_perm 8 2 0 3 1 4 6 7 5 0 1 3 (by decide)).trans nineJointBase8_2_2
theorem nineAdjacentFlag8_2_15 : nineAdjacentPossible [8,2,0,3,1,4,6,7,5]=false := (nineAdjacentPossible_leaf_perm 8 2 0 3 1 4 6 7 5 0 1 3 (by decide)).trans nineAdjacentBase8_2_2
theorem nineSequentialFlag8_2_15 : nineSequentialPossible [8,2,0,3,1,4,6,7,5]=false := (nineSequentialPossible_leaf_perm 8 2 0 3 1 4 6 7 5 0 1 3 (by decide)).trans nineSequentialBase8_2_2
theorem nineJointFlag8_2_16 : nineJointPossible [8,2,3,0,1,4,6,7,5]=false := (nineJointPossible_leaf_perm 8 2 3 0 1 4 6 7 5 0 1 3 (by decide)).trans nineJointBase8_2_2
theorem nineAdjacentFlag8_2_16 : nineAdjacentPossible [8,2,3,0,1,4,6,7,5]=false := (nineAdjacentPossible_leaf_perm 8 2 3 0 1 4 6 7 5 0 1 3 (by decide)).trans nineAdjacentBase8_2_2
theorem nineSequentialFlag8_2_16 : nineSequentialPossible [8,2,3,0,1,4,6,7,5]=false := (nineSequentialPossible_leaf_perm 8 2 3 0 1 4 6 7 5 0 1 3 (by decide)).trans nineSequentialBase8_2_2
theorem nineJointFlag8_2_17 : nineJointPossible [8,2,3,1,0,4,6,7,5]=false := (nineJointPossible_leaf_perm 8 2 3 1 0 4 6 7 5 0 1 3 (by decide)).trans nineJointBase8_2_2
theorem nineAdjacentFlag8_2_17 : nineAdjacentPossible [8,2,3,1,0,4,6,7,5]=false := (nineAdjacentPossible_leaf_perm 8 2 3 1 0 4 6 7 5 0 1 3 (by decide)).trans nineAdjacentBase8_2_2
theorem nineSequentialFlag8_2_17 : nineSequentialPossible [8,2,3,1,0,4,6,7,5]=false := (nineSequentialPossible_leaf_perm 8 2 3 1 0 4 6 7 5 0 1 3 (by decide)).trans nineSequentialBase8_2_2
theorem nineJointFlag8_2_18 : nineJointPossible [8,2,0,1,6,7,5,3,4]=false := (nineJointPossible_leaf_perm 8 2 0 1 6 7 5 3 4 0 1 6 (by decide)).trans nineJointBase8_2_3
theorem nineAdjacentFlag8_2_18 : nineAdjacentPossible [8,2,0,1,6,7,5,3,4]=false := (nineAdjacentPossible_leaf_perm 8 2 0 1 6 7 5 3 4 0 1 6 (by decide)).trans nineAdjacentBase8_2_3
theorem nineSequentialFlag8_2_18 : nineSequentialPossible [8,2,0,1,6,7,5,3,4]=false := (nineSequentialPossible_leaf_perm 8 2 0 1 6 7 5 3 4 0 1 6 (by decide)).trans nineSequentialBase8_2_3
theorem nineJointFlag8_2_19 : nineJointPossible [8,2,1,0,6,7,5,3,4]=false := (nineJointPossible_leaf_perm 8 2 1 0 6 7 5 3 4 0 1 6 (by decide)).trans nineJointBase8_2_3
theorem nineAdjacentFlag8_2_19 : nineAdjacentPossible [8,2,1,0,6,7,5,3,4]=false := (nineAdjacentPossible_leaf_perm 8 2 1 0 6 7 5 3 4 0 1 6 (by decide)).trans nineAdjacentBase8_2_3
theorem nineSequentialFlag8_2_19 : nineSequentialPossible [8,2,1,0,6,7,5,3,4]=false := (nineSequentialPossible_leaf_perm 8 2 1 0 6 7 5 3 4 0 1 6 (by decide)).trans nineSequentialBase8_2_3
theorem nineJointFlag8_2_20 : nineJointPossible [8,2,1,6,0,7,5,3,4]=false := (nineJointPossible_leaf_perm 8 2 1 6 0 7 5 3 4 0 1 6 (by decide)).trans nineJointBase8_2_3
theorem nineAdjacentFlag8_2_20 : nineAdjacentPossible [8,2,1,6,0,7,5,3,4]=false := (nineAdjacentPossible_leaf_perm 8 2 1 6 0 7 5 3 4 0 1 6 (by decide)).trans nineAdjacentBase8_2_3
theorem nineSequentialFlag8_2_20 : nineSequentialPossible [8,2,1,6,0,7,5,3,4]=false := (nineSequentialPossible_leaf_perm 8 2 1 6 0 7 5 3 4 0 1 6 (by decide)).trans nineSequentialBase8_2_3
theorem nineJointFlag8_2_21 : nineJointPossible [8,2,0,6,1,7,5,3,4]=false := (nineJointPossible_leaf_perm 8 2 0 6 1 7 5 3 4 0 1 6 (by decide)).trans nineJointBase8_2_3
theorem nineAdjacentFlag8_2_21 : nineAdjacentPossible [8,2,0,6,1,7,5,3,4]=false := (nineAdjacentPossible_leaf_perm 8 2 0 6 1 7 5 3 4 0 1 6 (by decide)).trans nineAdjacentBase8_2_3
theorem nineSequentialFlag8_2_21 : nineSequentialPossible [8,2,0,6,1,7,5,3,4]=false := (nineSequentialPossible_leaf_perm 8 2 0 6 1 7 5 3 4 0 1 6 (by decide)).trans nineSequentialBase8_2_3
theorem nineJointFlag8_2_22 : nineJointPossible [8,2,6,0,1,7,5,3,4]=false := (nineJointPossible_leaf_perm 8 2 6 0 1 7 5 3 4 0 1 6 (by decide)).trans nineJointBase8_2_3
theorem nineAdjacentFlag8_2_22 : nineAdjacentPossible [8,2,6,0,1,7,5,3,4]=false := (nineAdjacentPossible_leaf_perm 8 2 6 0 1 7 5 3 4 0 1 6 (by decide)).trans nineAdjacentBase8_2_3
theorem nineSequentialFlag8_2_22 : nineSequentialPossible [8,2,6,0,1,7,5,3,4]=false := (nineSequentialPossible_leaf_perm 8 2 6 0 1 7 5 3 4 0 1 6 (by decide)).trans nineSequentialBase8_2_3
theorem nineJointFlag8_2_23 : nineJointPossible [8,2,6,1,0,7,5,3,4]=false := (nineJointPossible_leaf_perm 8 2 6 1 0 7 5 3 4 0 1 6 (by decide)).trans nineJointBase8_2_3
theorem nineAdjacentFlag8_2_23 : nineAdjacentPossible [8,2,6,1,0,7,5,3,4]=false := (nineAdjacentPossible_leaf_perm 8 2 6 1 0 7 5 3 4 0 1 6 (by decide)).trans nineAdjacentBase8_2_3
theorem nineSequentialFlag8_2_23 : nineSequentialPossible [8,2,6,1,0,7,5,3,4]=false := (nineSequentialPossible_leaf_perm 8 2 6 1 0 7 5 3 4 0 1 6 (by decide)).trans nineSequentialBase8_2_3
theorem nineJointFlag8_2_24 : nineJointPossible [8,2,0,1,4,5,7,3,6]=false := (nineJointPossible_leaf_perm 8 2 0 1 4 5 7 3 6 0 1 4 (by decide)).trans nineJointBase8_2_4
theorem nineAdjacentFlag8_2_24 : nineAdjacentPossible [8,2,0,1,4,5,7,3,6]=false := (nineAdjacentPossible_leaf_perm 8 2 0 1 4 5 7 3 6 0 1 4 (by decide)).trans nineAdjacentBase8_2_4
theorem nineSequentialFlag8_2_24 : nineSequentialPossible [8,2,0,1,4,5,7,3,6]=false := (nineSequentialPossible_leaf_perm 8 2 0 1 4 5 7 3 6 0 1 4 (by decide)).trans nineSequentialBase8_2_4
theorem nineJointFlag8_2_25 : nineJointPossible [8,2,1,0,4,5,7,3,6]=false := (nineJointPossible_leaf_perm 8 2 1 0 4 5 7 3 6 0 1 4 (by decide)).trans nineJointBase8_2_4
theorem nineAdjacentFlag8_2_25 : nineAdjacentPossible [8,2,1,0,4,5,7,3,6]=false := (nineAdjacentPossible_leaf_perm 8 2 1 0 4 5 7 3 6 0 1 4 (by decide)).trans nineAdjacentBase8_2_4
theorem nineSequentialFlag8_2_25 : nineSequentialPossible [8,2,1,0,4,5,7,3,6]=false := (nineSequentialPossible_leaf_perm 8 2 1 0 4 5 7 3 6 0 1 4 (by decide)).trans nineSequentialBase8_2_4
theorem nineJointFlag8_2_26 : nineJointPossible [8,2,1,4,0,5,7,3,6]=false := (nineJointPossible_leaf_perm 8 2 1 4 0 5 7 3 6 0 1 4 (by decide)).trans nineJointBase8_2_4
theorem nineAdjacentFlag8_2_26 : nineAdjacentPossible [8,2,1,4,0,5,7,3,6]=false := (nineAdjacentPossible_leaf_perm 8 2 1 4 0 5 7 3 6 0 1 4 (by decide)).trans nineAdjacentBase8_2_4
theorem nineSequentialFlag8_2_26 : nineSequentialPossible [8,2,1,4,0,5,7,3,6]=false := (nineSequentialPossible_leaf_perm 8 2 1 4 0 5 7 3 6 0 1 4 (by decide)).trans nineSequentialBase8_2_4
theorem nineJointFlag8_2_27 : nineJointPossible [8,2,0,4,1,5,7,3,6]=false := (nineJointPossible_leaf_perm 8 2 0 4 1 5 7 3 6 0 1 4 (by decide)).trans nineJointBase8_2_4
theorem nineAdjacentFlag8_2_27 : nineAdjacentPossible [8,2,0,4,1,5,7,3,6]=false := (nineAdjacentPossible_leaf_perm 8 2 0 4 1 5 7 3 6 0 1 4 (by decide)).trans nineAdjacentBase8_2_4
theorem nineSequentialFlag8_2_27 : nineSequentialPossible [8,2,0,4,1,5,7,3,6]=false := (nineSequentialPossible_leaf_perm 8 2 0 4 1 5 7 3 6 0 1 4 (by decide)).trans nineSequentialBase8_2_4
theorem nineJointFlag8_2_28 : nineJointPossible [8,2,4,0,1,5,7,3,6]=false := (nineJointPossible_leaf_perm 8 2 4 0 1 5 7 3 6 0 1 4 (by decide)).trans nineJointBase8_2_4
theorem nineAdjacentFlag8_2_28 : nineAdjacentPossible [8,2,4,0,1,5,7,3,6]=false := (nineAdjacentPossible_leaf_perm 8 2 4 0 1 5 7 3 6 0 1 4 (by decide)).trans nineAdjacentBase8_2_4
theorem nineSequentialFlag8_2_28 : nineSequentialPossible [8,2,4,0,1,5,7,3,6]=false := (nineSequentialPossible_leaf_perm 8 2 4 0 1 5 7 3 6 0 1 4 (by decide)).trans nineSequentialBase8_2_4
theorem nineJointFlag8_2_29 : nineJointPossible [8,2,4,1,0,5,7,3,6]=false := (nineJointPossible_leaf_perm 8 2 4 1 0 5 7 3 6 0 1 4 (by decide)).trans nineJointBase8_2_4
theorem nineAdjacentFlag8_2_29 : nineAdjacentPossible [8,2,4,1,0,5,7,3,6]=false := (nineAdjacentPossible_leaf_perm 8 2 4 1 0 5 7 3 6 0 1 4 (by decide)).trans nineAdjacentBase8_2_4
theorem nineSequentialFlag8_2_29 : nineSequentialPossible [8,2,4,1,0,5,7,3,6]=false := (nineSequentialPossible_leaf_perm 8 2 4 1 0 5 7 3 6 0 1 4 (by decide)).trans nineSequentialBase8_2_4
theorem nineJointFlag8_2_30 : nineJointPossible [8,2,0,1,4,7,3,5,6]=false := (nineJointPossible_leaf_perm 8 2 0 1 4 7 3 5 6 0 1 4 (by decide)).trans nineJointBase8_2_5
theorem nineAdjacentFlag8_2_30 : nineAdjacentPossible [8,2,0,1,4,7,3,5,6]=false := (nineAdjacentPossible_leaf_perm 8 2 0 1 4 7 3 5 6 0 1 4 (by decide)).trans nineAdjacentBase8_2_5
theorem nineSequentialFlag8_2_30 : nineSequentialPossible [8,2,0,1,4,7,3,5,6]=false := (nineSequentialPossible_leaf_perm 8 2 0 1 4 7 3 5 6 0 1 4 (by decide)).trans nineSequentialBase8_2_5
theorem nineJointFlag8_2_31 : nineJointPossible [8,2,1,0,4,7,3,5,6]=false := (nineJointPossible_leaf_perm 8 2 1 0 4 7 3 5 6 0 1 4 (by decide)).trans nineJointBase8_2_5
theorem nineAdjacentFlag8_2_31 : nineAdjacentPossible [8,2,1,0,4,7,3,5,6]=false := (nineAdjacentPossible_leaf_perm 8 2 1 0 4 7 3 5 6 0 1 4 (by decide)).trans nineAdjacentBase8_2_5
theorem nineSequentialFlag8_2_31 : nineSequentialPossible [8,2,1,0,4,7,3,5,6]=false := (nineSequentialPossible_leaf_perm 8 2 1 0 4 7 3 5 6 0 1 4 (by decide)).trans nineSequentialBase8_2_5
theorem nineJointFlag8_2_32 : nineJointPossible [8,2,1,4,0,7,3,5,6]=false := (nineJointPossible_leaf_perm 8 2 1 4 0 7 3 5 6 0 1 4 (by decide)).trans nineJointBase8_2_5
theorem nineAdjacentFlag8_2_32 : nineAdjacentPossible [8,2,1,4,0,7,3,5,6]=false := (nineAdjacentPossible_leaf_perm 8 2 1 4 0 7 3 5 6 0 1 4 (by decide)).trans nineAdjacentBase8_2_5
theorem nineSequentialFlag8_2_32 : nineSequentialPossible [8,2,1,4,0,7,3,5,6]=false := (nineSequentialPossible_leaf_perm 8 2 1 4 0 7 3 5 6 0 1 4 (by decide)).trans nineSequentialBase8_2_5
theorem nineJointFlag8_2_33 : nineJointPossible [8,2,0,4,1,7,3,5,6]=false := (nineJointPossible_leaf_perm 8 2 0 4 1 7 3 5 6 0 1 4 (by decide)).trans nineJointBase8_2_5
theorem nineAdjacentFlag8_2_33 : nineAdjacentPossible [8,2,0,4,1,7,3,5,6]=false := (nineAdjacentPossible_leaf_perm 8 2 0 4 1 7 3 5 6 0 1 4 (by decide)).trans nineAdjacentBase8_2_5
theorem nineSequentialFlag8_2_33 : nineSequentialPossible [8,2,0,4,1,7,3,5,6]=false := (nineSequentialPossible_leaf_perm 8 2 0 4 1 7 3 5 6 0 1 4 (by decide)).trans nineSequentialBase8_2_5
theorem nineJointFlag8_2_34 : nineJointPossible [8,2,4,0,1,7,3,5,6]=false := (nineJointPossible_leaf_perm 8 2 4 0 1 7 3 5 6 0 1 4 (by decide)).trans nineJointBase8_2_5
theorem nineAdjacentFlag8_2_34 : nineAdjacentPossible [8,2,4,0,1,7,3,5,6]=false := (nineAdjacentPossible_leaf_perm 8 2 4 0 1 7 3 5 6 0 1 4 (by decide)).trans nineAdjacentBase8_2_5
theorem nineSequentialFlag8_2_34 : nineSequentialPossible [8,2,4,0,1,7,3,5,6]=false := (nineSequentialPossible_leaf_perm 8 2 4 0 1 7 3 5 6 0 1 4 (by decide)).trans nineSequentialBase8_2_5
theorem nineJointFlag8_2_35 : nineJointPossible [8,2,4,1,0,7,3,5,6]=false := (nineJointPossible_leaf_perm 8 2 4 1 0 7 3 5 6 0 1 4 (by decide)).trans nineJointBase8_2_5
theorem nineAdjacentFlag8_2_35 : nineAdjacentPossible [8,2,4,1,0,7,3,5,6]=false := (nineAdjacentPossible_leaf_perm 8 2 4 1 0 7 3 5 6 0 1 4 (by decide)).trans nineAdjacentBase8_2_5
theorem nineSequentialFlag8_2_35 : nineSequentialPossible [8,2,4,1,0,7,3,5,6]=false := (nineSequentialPossible_leaf_perm 8 2 4 1 0 7 3 5 6 0 1 4 (by decide)).trans nineSequentialBase8_2_5
theorem nineJointFlag8_2_36 : nineJointPossible [8,2,0,1,4,7,5,6,3]=false := (nineJointPossible_leaf_perm 8 2 0 1 4 7 5 6 3 0 1 4 (by decide)).trans nineJointBase8_2_6
theorem nineAdjacentFlag8_2_36 : nineAdjacentPossible [8,2,0,1,4,7,5,6,3]=false := (nineAdjacentPossible_leaf_perm 8 2 0 1 4 7 5 6 3 0 1 4 (by decide)).trans nineAdjacentBase8_2_6
theorem nineSequentialFlag8_2_36 : nineSequentialPossible [8,2,0,1,4,7,5,6,3]=false := (nineSequentialPossible_leaf_perm 8 2 0 1 4 7 5 6 3 0 1 4 (by decide)).trans nineSequentialBase8_2_6
theorem nineJointFlag8_2_37 : nineJointPossible [8,2,1,0,4,7,5,6,3]=false := (nineJointPossible_leaf_perm 8 2 1 0 4 7 5 6 3 0 1 4 (by decide)).trans nineJointBase8_2_6
theorem nineAdjacentFlag8_2_37 : nineAdjacentPossible [8,2,1,0,4,7,5,6,3]=false := (nineAdjacentPossible_leaf_perm 8 2 1 0 4 7 5 6 3 0 1 4 (by decide)).trans nineAdjacentBase8_2_6
theorem nineSequentialFlag8_2_37 : nineSequentialPossible [8,2,1,0,4,7,5,6,3]=false := (nineSequentialPossible_leaf_perm 8 2 1 0 4 7 5 6 3 0 1 4 (by decide)).trans nineSequentialBase8_2_6
theorem nineJointFlag8_2_38 : nineJointPossible [8,2,1,4,0,7,5,6,3]=false := (nineJointPossible_leaf_perm 8 2 1 4 0 7 5 6 3 0 1 4 (by decide)).trans nineJointBase8_2_6
theorem nineAdjacentFlag8_2_38 : nineAdjacentPossible [8,2,1,4,0,7,5,6,3]=false := (nineAdjacentPossible_leaf_perm 8 2 1 4 0 7 5 6 3 0 1 4 (by decide)).trans nineAdjacentBase8_2_6
theorem nineSequentialFlag8_2_38 : nineSequentialPossible [8,2,1,4,0,7,5,6,3]=false := (nineSequentialPossible_leaf_perm 8 2 1 4 0 7 5 6 3 0 1 4 (by decide)).trans nineSequentialBase8_2_6
theorem nineJointFlag8_2_39 : nineJointPossible [8,2,0,4,1,7,5,6,3]=false := (nineJointPossible_leaf_perm 8 2 0 4 1 7 5 6 3 0 1 4 (by decide)).trans nineJointBase8_2_6
theorem nineAdjacentFlag8_2_39 : nineAdjacentPossible [8,2,0,4,1,7,5,6,3]=false := (nineAdjacentPossible_leaf_perm 8 2 0 4 1 7 5 6 3 0 1 4 (by decide)).trans nineAdjacentBase8_2_6
theorem nineSequentialFlag8_2_39 : nineSequentialPossible [8,2,0,4,1,7,5,6,3]=false := (nineSequentialPossible_leaf_perm 8 2 0 4 1 7 5 6 3 0 1 4 (by decide)).trans nineSequentialBase8_2_6
theorem nineJointFlag8_2_40 : nineJointPossible [8,2,4,0,1,7,5,6,3]=false := (nineJointPossible_leaf_perm 8 2 4 0 1 7 5 6 3 0 1 4 (by decide)).trans nineJointBase8_2_6
theorem nineAdjacentFlag8_2_40 : nineAdjacentPossible [8,2,4,0,1,7,5,6,3]=false := (nineAdjacentPossible_leaf_perm 8 2 4 0 1 7 5 6 3 0 1 4 (by decide)).trans nineAdjacentBase8_2_6
theorem nineSequentialFlag8_2_40 : nineSequentialPossible [8,2,4,0,1,7,5,6,3]=false := (nineSequentialPossible_leaf_perm 8 2 4 0 1 7 5 6 3 0 1 4 (by decide)).trans nineSequentialBase8_2_6
theorem nineJointFlag8_2_41 : nineJointPossible [8,2,4,1,0,7,5,6,3]=false := (nineJointPossible_leaf_perm 8 2 4 1 0 7 5 6 3 0 1 4 (by decide)).trans nineJointBase8_2_6
theorem nineAdjacentFlag8_2_41 : nineAdjacentPossible [8,2,4,1,0,7,5,6,3]=false := (nineAdjacentPossible_leaf_perm 8 2 4 1 0 7 5 6 3 0 1 4 (by decide)).trans nineAdjacentBase8_2_6
theorem nineSequentialFlag8_2_41 : nineSequentialPossible [8,2,4,1,0,7,5,6,3]=false := (nineSequentialPossible_leaf_perm 8 2 4 1 0 7 5 6 3 0 1 4 (by decide)).trans nineSequentialBase8_2_6
theorem nineJointFlag8_2_42 : nineJointPossible [8,2,0,1,4,3,7,6,5]=false := (nineJointPossible_leaf_perm 8 2 0 1 4 3 7 6 5 0 1 4 (by decide)).trans nineJointBase8_2_7
theorem nineAdjacentFlag8_2_42 : nineAdjacentPossible [8,2,0,1,4,3,7,6,5]=false := (nineAdjacentPossible_leaf_perm 8 2 0 1 4 3 7 6 5 0 1 4 (by decide)).trans nineAdjacentBase8_2_7
theorem nineSequentialFlag8_2_42 : nineSequentialPossible [8,2,0,1,4,3,7,6,5]=false := (nineSequentialPossible_leaf_perm 8 2 0 1 4 3 7 6 5 0 1 4 (by decide)).trans nineSequentialBase8_2_7
theorem nineJointFlag8_2_43 : nineJointPossible [8,2,1,0,4,3,7,6,5]=false := (nineJointPossible_leaf_perm 8 2 1 0 4 3 7 6 5 0 1 4 (by decide)).trans nineJointBase8_2_7
theorem nineAdjacentFlag8_2_43 : nineAdjacentPossible [8,2,1,0,4,3,7,6,5]=false := (nineAdjacentPossible_leaf_perm 8 2 1 0 4 3 7 6 5 0 1 4 (by decide)).trans nineAdjacentBase8_2_7
theorem nineSequentialFlag8_2_43 : nineSequentialPossible [8,2,1,0,4,3,7,6,5]=false := (nineSequentialPossible_leaf_perm 8 2 1 0 4 3 7 6 5 0 1 4 (by decide)).trans nineSequentialBase8_2_7
theorem nineJointFlag8_2_44 : nineJointPossible [8,2,1,4,0,3,7,6,5]=false := (nineJointPossible_leaf_perm 8 2 1 4 0 3 7 6 5 0 1 4 (by decide)).trans nineJointBase8_2_7
theorem nineAdjacentFlag8_2_44 : nineAdjacentPossible [8,2,1,4,0,3,7,6,5]=false := (nineAdjacentPossible_leaf_perm 8 2 1 4 0 3 7 6 5 0 1 4 (by decide)).trans nineAdjacentBase8_2_7
theorem nineSequentialFlag8_2_44 : nineSequentialPossible [8,2,1,4,0,3,7,6,5]=false := (nineSequentialPossible_leaf_perm 8 2 1 4 0 3 7 6 5 0 1 4 (by decide)).trans nineSequentialBase8_2_7
theorem nineJointFlag8_2_45 : nineJointPossible [8,2,0,4,1,3,7,6,5]=false := (nineJointPossible_leaf_perm 8 2 0 4 1 3 7 6 5 0 1 4 (by decide)).trans nineJointBase8_2_7
theorem nineAdjacentFlag8_2_45 : nineAdjacentPossible [8,2,0,4,1,3,7,6,5]=false := (nineAdjacentPossible_leaf_perm 8 2 0 4 1 3 7 6 5 0 1 4 (by decide)).trans nineAdjacentBase8_2_7
theorem nineSequentialFlag8_2_45 : nineSequentialPossible [8,2,0,4,1,3,7,6,5]=false := (nineSequentialPossible_leaf_perm 8 2 0 4 1 3 7 6 5 0 1 4 (by decide)).trans nineSequentialBase8_2_7
theorem nineJointFlag8_2_46 : nineJointPossible [8,2,4,0,1,3,7,6,5]=false := (nineJointPossible_leaf_perm 8 2 4 0 1 3 7 6 5 0 1 4 (by decide)).trans nineJointBase8_2_7
theorem nineAdjacentFlag8_2_46 : nineAdjacentPossible [8,2,4,0,1,3,7,6,5]=false := (nineAdjacentPossible_leaf_perm 8 2 4 0 1 3 7 6 5 0 1 4 (by decide)).trans nineAdjacentBase8_2_7
theorem nineSequentialFlag8_2_46 : nineSequentialPossible [8,2,4,0,1,3,7,6,5]=false := (nineSequentialPossible_leaf_perm 8 2 4 0 1 3 7 6 5 0 1 4 (by decide)).trans nineSequentialBase8_2_7
theorem nineJointFlag8_2_47 : nineJointPossible [8,2,4,1,0,3,7,6,5]=false := (nineJointPossible_leaf_perm 8 2 4 1 0 3 7 6 5 0 1 4 (by decide)).trans nineJointBase8_2_7
theorem nineAdjacentFlag8_2_47 : nineAdjacentPossible [8,2,4,1,0,3,7,6,5]=false := (nineAdjacentPossible_leaf_perm 8 2 4 1 0 3 7 6 5 0 1 4 (by decide)).trans nineAdjacentBase8_2_7
theorem nineSequentialFlag8_2_47 : nineSequentialPossible [8,2,4,1,0,3,7,6,5]=false := (nineSequentialPossible_leaf_perm 8 2 4 1 0 3 7 6 5 0 1 4 (by decide)).trans nineSequentialBase8_2_7

end ExactPath.TipGap.Finite
