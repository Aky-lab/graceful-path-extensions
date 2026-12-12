import ExactPath.TipGapNinePair83
import ExactPath.TipGapNineMoveFastCheck
import ExactPath.TipGapNineTwinSymmetry

namespace ExactPath.TipGap.Finite
set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option Elab.async false

theorem nineJointBase8_3_0 : nineJointPossible [8,3,0,1,2,5,7,6,4]=false := by decide +kernel
theorem nineAdjacentBase8_3_0 : nineAdjacentPossible [8,3,0,1,2,5,7,6,4]=false := by decide +kernel
theorem nineSequentialBase8_3_0 : nineSequentialPossible [8,3,0,1,2,5,7,6,4]=false := by decide +kernel
theorem nineJointBase8_3_1 : nineJointPossible [8,3,0,1,2,7,5,4,6]=false := by decide +kernel
theorem nineAdjacentBase8_3_1 : nineAdjacentPossible [8,3,0,1,2,7,5,4,6]=false := by decide +kernel
theorem nineSequentialBase8_3_1 : nineSequentialPossible [8,3,0,1,2,7,5,4,6]=false := by decide +kernel
theorem nineJointFlag8_3_0 : nineJointPossible [8,3,0,1,2,5,7,6,4]=false := (nineJointPossible_leaf_perm 8 3 0 1 2 5 7 6 4 0 1 2 (by decide)).trans nineJointBase8_3_0
theorem nineAdjacentFlag8_3_0 : nineAdjacentPossible [8,3,0,1,2,5,7,6,4]=false := (nineAdjacentPossible_leaf_perm 8 3 0 1 2 5 7 6 4 0 1 2 (by decide)).trans nineAdjacentBase8_3_0
theorem nineSequentialFlag8_3_0 : nineSequentialPossible [8,3,0,1,2,5,7,6,4]=false := (nineSequentialPossible_leaf_perm 8 3 0 1 2 5 7 6 4 0 1 2 (by decide)).trans nineSequentialBase8_3_0
theorem nineJointFlag8_3_1 : nineJointPossible [8,3,1,0,2,5,7,6,4]=false := (nineJointPossible_leaf_perm 8 3 1 0 2 5 7 6 4 0 1 2 (by decide)).trans nineJointBase8_3_0
theorem nineAdjacentFlag8_3_1 : nineAdjacentPossible [8,3,1,0,2,5,7,6,4]=false := (nineAdjacentPossible_leaf_perm 8 3 1 0 2 5 7 6 4 0 1 2 (by decide)).trans nineAdjacentBase8_3_0
theorem nineSequentialFlag8_3_1 : nineSequentialPossible [8,3,1,0,2,5,7,6,4]=false := (nineSequentialPossible_leaf_perm 8 3 1 0 2 5 7 6 4 0 1 2 (by decide)).trans nineSequentialBase8_3_0
theorem nineJointFlag8_3_2 : nineJointPossible [8,3,1,2,0,5,7,6,4]=false := (nineJointPossible_leaf_perm 8 3 1 2 0 5 7 6 4 0 1 2 (by decide)).trans nineJointBase8_3_0
theorem nineAdjacentFlag8_3_2 : nineAdjacentPossible [8,3,1,2,0,5,7,6,4]=false := (nineAdjacentPossible_leaf_perm 8 3 1 2 0 5 7 6 4 0 1 2 (by decide)).trans nineAdjacentBase8_3_0
theorem nineSequentialFlag8_3_2 : nineSequentialPossible [8,3,1,2,0,5,7,6,4]=false := (nineSequentialPossible_leaf_perm 8 3 1 2 0 5 7 6 4 0 1 2 (by decide)).trans nineSequentialBase8_3_0
theorem nineJointFlag8_3_3 : nineJointPossible [8,3,0,2,1,5,7,6,4]=false := (nineJointPossible_leaf_perm 8 3 0 2 1 5 7 6 4 0 1 2 (by decide)).trans nineJointBase8_3_0
theorem nineAdjacentFlag8_3_3 : nineAdjacentPossible [8,3,0,2,1,5,7,6,4]=false := (nineAdjacentPossible_leaf_perm 8 3 0 2 1 5 7 6 4 0 1 2 (by decide)).trans nineAdjacentBase8_3_0
theorem nineSequentialFlag8_3_3 : nineSequentialPossible [8,3,0,2,1,5,7,6,4]=false := (nineSequentialPossible_leaf_perm 8 3 0 2 1 5 7 6 4 0 1 2 (by decide)).trans nineSequentialBase8_3_0
theorem nineJointFlag8_3_4 : nineJointPossible [8,3,2,0,1,5,7,6,4]=false := (nineJointPossible_leaf_perm 8 3 2 0 1 5 7 6 4 0 1 2 (by decide)).trans nineJointBase8_3_0
theorem nineAdjacentFlag8_3_4 : nineAdjacentPossible [8,3,2,0,1,5,7,6,4]=false := (nineAdjacentPossible_leaf_perm 8 3 2 0 1 5 7 6 4 0 1 2 (by decide)).trans nineAdjacentBase8_3_0
theorem nineSequentialFlag8_3_4 : nineSequentialPossible [8,3,2,0,1,5,7,6,4]=false := (nineSequentialPossible_leaf_perm 8 3 2 0 1 5 7 6 4 0 1 2 (by decide)).trans nineSequentialBase8_3_0
theorem nineJointFlag8_3_5 : nineJointPossible [8,3,2,1,0,5,7,6,4]=false := (nineJointPossible_leaf_perm 8 3 2 1 0 5 7 6 4 0 1 2 (by decide)).trans nineJointBase8_3_0
theorem nineAdjacentFlag8_3_5 : nineAdjacentPossible [8,3,2,1,0,5,7,6,4]=false := (nineAdjacentPossible_leaf_perm 8 3 2 1 0 5 7 6 4 0 1 2 (by decide)).trans nineAdjacentBase8_3_0
theorem nineSequentialFlag8_3_5 : nineSequentialPossible [8,3,2,1,0,5,7,6,4]=false := (nineSequentialPossible_leaf_perm 8 3 2 1 0 5 7 6 4 0 1 2 (by decide)).trans nineSequentialBase8_3_0
theorem nineJointFlag8_3_6 : nineJointPossible [8,3,0,1,2,7,5,4,6]=false := (nineJointPossible_leaf_perm 8 3 0 1 2 7 5 4 6 0 1 2 (by decide)).trans nineJointBase8_3_1
theorem nineAdjacentFlag8_3_6 : nineAdjacentPossible [8,3,0,1,2,7,5,4,6]=false := (nineAdjacentPossible_leaf_perm 8 3 0 1 2 7 5 4 6 0 1 2 (by decide)).trans nineAdjacentBase8_3_1
theorem nineSequentialFlag8_3_6 : nineSequentialPossible [8,3,0,1,2,7,5,4,6]=false := (nineSequentialPossible_leaf_perm 8 3 0 1 2 7 5 4 6 0 1 2 (by decide)).trans nineSequentialBase8_3_1
theorem nineJointFlag8_3_7 : nineJointPossible [8,3,1,0,2,7,5,4,6]=false := (nineJointPossible_leaf_perm 8 3 1 0 2 7 5 4 6 0 1 2 (by decide)).trans nineJointBase8_3_1
theorem nineAdjacentFlag8_3_7 : nineAdjacentPossible [8,3,1,0,2,7,5,4,6]=false := (nineAdjacentPossible_leaf_perm 8 3 1 0 2 7 5 4 6 0 1 2 (by decide)).trans nineAdjacentBase8_3_1
theorem nineSequentialFlag8_3_7 : nineSequentialPossible [8,3,1,0,2,7,5,4,6]=false := (nineSequentialPossible_leaf_perm 8 3 1 0 2 7 5 4 6 0 1 2 (by decide)).trans nineSequentialBase8_3_1
theorem nineJointFlag8_3_8 : nineJointPossible [8,3,1,2,0,7,5,4,6]=false := (nineJointPossible_leaf_perm 8 3 1 2 0 7 5 4 6 0 1 2 (by decide)).trans nineJointBase8_3_1
theorem nineAdjacentFlag8_3_8 : nineAdjacentPossible [8,3,1,2,0,7,5,4,6]=false := (nineAdjacentPossible_leaf_perm 8 3 1 2 0 7 5 4 6 0 1 2 (by decide)).trans nineAdjacentBase8_3_1
theorem nineSequentialFlag8_3_8 : nineSequentialPossible [8,3,1,2,0,7,5,4,6]=false := (nineSequentialPossible_leaf_perm 8 3 1 2 0 7 5 4 6 0 1 2 (by decide)).trans nineSequentialBase8_3_1
theorem nineJointFlag8_3_9 : nineJointPossible [8,3,0,2,1,7,5,4,6]=false := (nineJointPossible_leaf_perm 8 3 0 2 1 7 5 4 6 0 1 2 (by decide)).trans nineJointBase8_3_1
theorem nineAdjacentFlag8_3_9 : nineAdjacentPossible [8,3,0,2,1,7,5,4,6]=false := (nineAdjacentPossible_leaf_perm 8 3 0 2 1 7 5 4 6 0 1 2 (by decide)).trans nineAdjacentBase8_3_1
theorem nineSequentialFlag8_3_9 : nineSequentialPossible [8,3,0,2,1,7,5,4,6]=false := (nineSequentialPossible_leaf_perm 8 3 0 2 1 7 5 4 6 0 1 2 (by decide)).trans nineSequentialBase8_3_1
theorem nineJointFlag8_3_10 : nineJointPossible [8,3,2,0,1,7,5,4,6]=false := (nineJointPossible_leaf_perm 8 3 2 0 1 7 5 4 6 0 1 2 (by decide)).trans nineJointBase8_3_1
theorem nineAdjacentFlag8_3_10 : nineAdjacentPossible [8,3,2,0,1,7,5,4,6]=false := (nineAdjacentPossible_leaf_perm 8 3 2 0 1 7 5 4 6 0 1 2 (by decide)).trans nineAdjacentBase8_3_1
theorem nineSequentialFlag8_3_10 : nineSequentialPossible [8,3,2,0,1,7,5,4,6]=false := (nineSequentialPossible_leaf_perm 8 3 2 0 1 7 5 4 6 0 1 2 (by decide)).trans nineSequentialBase8_3_1
theorem nineJointFlag8_3_11 : nineJointPossible [8,3,2,1,0,7,5,4,6]=false := (nineJointPossible_leaf_perm 8 3 2 1 0 7 5 4 6 0 1 2 (by decide)).trans nineJointBase8_3_1
theorem nineAdjacentFlag8_3_11 : nineAdjacentPossible [8,3,2,1,0,7,5,4,6]=false := (nineAdjacentPossible_leaf_perm 8 3 2 1 0 7 5 4 6 0 1 2 (by decide)).trans nineAdjacentBase8_3_1
theorem nineSequentialFlag8_3_11 : nineSequentialPossible [8,3,2,1,0,7,5,4,6]=false := (nineSequentialPossible_leaf_perm 8 3 2 1 0 7 5 4 6 0 1 2 (by decide)).trans nineSequentialBase8_3_1

end ExactPath.TipGap.Finite
