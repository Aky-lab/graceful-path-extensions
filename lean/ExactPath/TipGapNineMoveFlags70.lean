import ExactPath.TipGapNinePair70
import ExactPath.TipGapNineMoveFastCheck
import ExactPath.TipGapNineTwinSymmetry

namespace ExactPath.TipGap.Finite
set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option Elab.async false

theorem nineJointBase7_0_0 : nineJointPossible [7,0,1,2,6,8,3,4,5]=false := by decide +kernel
theorem nineAdjacentBase7_0_0 : nineAdjacentPossible [7,0,1,2,6,8,3,4,5]=false := by decide +kernel
theorem nineSequentialBase7_0_0 : nineSequentialPossible [7,0,1,2,6,8,3,4,5]=false := by decide +kernel
theorem nineJointBase7_0_1 : nineJointPossible [7,0,1,2,6,3,8,5,4]=false := by decide +kernel
theorem nineAdjacentBase7_0_1 : nineAdjacentPossible [7,0,1,2,6,3,8,5,4]=false := by decide +kernel
theorem nineSequentialBase7_0_1 : nineSequentialPossible [7,0,1,2,6,3,8,5,4]=false := by decide +kernel
theorem nineJointBase7_0_2 : nineJointPossible [7,0,3,4,5,8,1,2,6]=false := by decide +kernel
theorem nineAdjacentBase7_0_2 : nineAdjacentPossible [7,0,3,4,5,8,1,2,6]=false := by decide +kernel
theorem nineSequentialBase7_0_2 : nineSequentialPossible [7,0,3,4,5,8,1,2,6]=false := by decide +kernel
theorem nineJointBase7_0_3 : nineJointPossible [7,0,3,4,5,1,8,6,2]=false := by decide +kernel
theorem nineAdjacentBase7_0_3 : nineAdjacentPossible [7,0,3,4,5,1,8,6,2]=false := by decide +kernel
theorem nineSequentialBase7_0_3 : nineSequentialPossible [7,0,3,4,5,1,8,6,2]=false := by decide +kernel
theorem nineJointFlag7_0_0 : nineJointPossible [7,0,1,2,6,8,3,4,5]=false := (nineJointPossible_leaf_perm 7 0 1 2 6 8 3 4 5 1 2 6 (by decide)).trans nineJointBase7_0_0
theorem nineAdjacentFlag7_0_0 : nineAdjacentPossible [7,0,1,2,6,8,3,4,5]=false := (nineAdjacentPossible_leaf_perm 7 0 1 2 6 8 3 4 5 1 2 6 (by decide)).trans nineAdjacentBase7_0_0
theorem nineSequentialFlag7_0_0 : nineSequentialPossible [7,0,1,2,6,8,3,4,5]=false := (nineSequentialPossible_leaf_perm 7 0 1 2 6 8 3 4 5 1 2 6 (by decide)).trans nineSequentialBase7_0_0
theorem nineJointFlag7_0_1 : nineJointPossible [7,0,2,1,6,8,3,4,5]=false := (nineJointPossible_leaf_perm 7 0 2 1 6 8 3 4 5 1 2 6 (by decide)).trans nineJointBase7_0_0
theorem nineAdjacentFlag7_0_1 : nineAdjacentPossible [7,0,2,1,6,8,3,4,5]=false := (nineAdjacentPossible_leaf_perm 7 0 2 1 6 8 3 4 5 1 2 6 (by decide)).trans nineAdjacentBase7_0_0
theorem nineSequentialFlag7_0_1 : nineSequentialPossible [7,0,2,1,6,8,3,4,5]=false := (nineSequentialPossible_leaf_perm 7 0 2 1 6 8 3 4 5 1 2 6 (by decide)).trans nineSequentialBase7_0_0
theorem nineJointFlag7_0_2 : nineJointPossible [7,0,2,6,1,8,3,4,5]=false := (nineJointPossible_leaf_perm 7 0 2 6 1 8 3 4 5 1 2 6 (by decide)).trans nineJointBase7_0_0
theorem nineAdjacentFlag7_0_2 : nineAdjacentPossible [7,0,2,6,1,8,3,4,5]=false := (nineAdjacentPossible_leaf_perm 7 0 2 6 1 8 3 4 5 1 2 6 (by decide)).trans nineAdjacentBase7_0_0
theorem nineSequentialFlag7_0_2 : nineSequentialPossible [7,0,2,6,1,8,3,4,5]=false := (nineSequentialPossible_leaf_perm 7 0 2 6 1 8 3 4 5 1 2 6 (by decide)).trans nineSequentialBase7_0_0
theorem nineJointFlag7_0_3 : nineJointPossible [7,0,1,6,2,8,3,4,5]=false := (nineJointPossible_leaf_perm 7 0 1 6 2 8 3 4 5 1 2 6 (by decide)).trans nineJointBase7_0_0
theorem nineAdjacentFlag7_0_3 : nineAdjacentPossible [7,0,1,6,2,8,3,4,5]=false := (nineAdjacentPossible_leaf_perm 7 0 1 6 2 8 3 4 5 1 2 6 (by decide)).trans nineAdjacentBase7_0_0
theorem nineSequentialFlag7_0_3 : nineSequentialPossible [7,0,1,6,2,8,3,4,5]=false := (nineSequentialPossible_leaf_perm 7 0 1 6 2 8 3 4 5 1 2 6 (by decide)).trans nineSequentialBase7_0_0
theorem nineJointFlag7_0_4 : nineJointPossible [7,0,6,1,2,8,3,4,5]=false := (nineJointPossible_leaf_perm 7 0 6 1 2 8 3 4 5 1 2 6 (by decide)).trans nineJointBase7_0_0
theorem nineAdjacentFlag7_0_4 : nineAdjacentPossible [7,0,6,1,2,8,3,4,5]=false := (nineAdjacentPossible_leaf_perm 7 0 6 1 2 8 3 4 5 1 2 6 (by decide)).trans nineAdjacentBase7_0_0
theorem nineSequentialFlag7_0_4 : nineSequentialPossible [7,0,6,1,2,8,3,4,5]=false := (nineSequentialPossible_leaf_perm 7 0 6 1 2 8 3 4 5 1 2 6 (by decide)).trans nineSequentialBase7_0_0
theorem nineJointFlag7_0_5 : nineJointPossible [7,0,6,2,1,8,3,4,5]=false := (nineJointPossible_leaf_perm 7 0 6 2 1 8 3 4 5 1 2 6 (by decide)).trans nineJointBase7_0_0
theorem nineAdjacentFlag7_0_5 : nineAdjacentPossible [7,0,6,2,1,8,3,4,5]=false := (nineAdjacentPossible_leaf_perm 7 0 6 2 1 8 3 4 5 1 2 6 (by decide)).trans nineAdjacentBase7_0_0
theorem nineSequentialFlag7_0_5 : nineSequentialPossible [7,0,6,2,1,8,3,4,5]=false := (nineSequentialPossible_leaf_perm 7 0 6 2 1 8 3 4 5 1 2 6 (by decide)).trans nineSequentialBase7_0_0
theorem nineJointFlag7_0_6 : nineJointPossible [7,0,1,2,6,3,8,5,4]=false := (nineJointPossible_leaf_perm 7 0 1 2 6 3 8 5 4 1 2 6 (by decide)).trans nineJointBase7_0_1
theorem nineAdjacentFlag7_0_6 : nineAdjacentPossible [7,0,1,2,6,3,8,5,4]=false := (nineAdjacentPossible_leaf_perm 7 0 1 2 6 3 8 5 4 1 2 6 (by decide)).trans nineAdjacentBase7_0_1
theorem nineSequentialFlag7_0_6 : nineSequentialPossible [7,0,1,2,6,3,8,5,4]=false := (nineSequentialPossible_leaf_perm 7 0 1 2 6 3 8 5 4 1 2 6 (by decide)).trans nineSequentialBase7_0_1
theorem nineJointFlag7_0_7 : nineJointPossible [7,0,2,1,6,3,8,5,4]=false := (nineJointPossible_leaf_perm 7 0 2 1 6 3 8 5 4 1 2 6 (by decide)).trans nineJointBase7_0_1
theorem nineAdjacentFlag7_0_7 : nineAdjacentPossible [7,0,2,1,6,3,8,5,4]=false := (nineAdjacentPossible_leaf_perm 7 0 2 1 6 3 8 5 4 1 2 6 (by decide)).trans nineAdjacentBase7_0_1
theorem nineSequentialFlag7_0_7 : nineSequentialPossible [7,0,2,1,6,3,8,5,4]=false := (nineSequentialPossible_leaf_perm 7 0 2 1 6 3 8 5 4 1 2 6 (by decide)).trans nineSequentialBase7_0_1
theorem nineJointFlag7_0_8 : nineJointPossible [7,0,2,6,1,3,8,5,4]=false := (nineJointPossible_leaf_perm 7 0 2 6 1 3 8 5 4 1 2 6 (by decide)).trans nineJointBase7_0_1
theorem nineAdjacentFlag7_0_8 : nineAdjacentPossible [7,0,2,6,1,3,8,5,4]=false := (nineAdjacentPossible_leaf_perm 7 0 2 6 1 3 8 5 4 1 2 6 (by decide)).trans nineAdjacentBase7_0_1
theorem nineSequentialFlag7_0_8 : nineSequentialPossible [7,0,2,6,1,3,8,5,4]=false := (nineSequentialPossible_leaf_perm 7 0 2 6 1 3 8 5 4 1 2 6 (by decide)).trans nineSequentialBase7_0_1
theorem nineJointFlag7_0_9 : nineJointPossible [7,0,1,6,2,3,8,5,4]=false := (nineJointPossible_leaf_perm 7 0 1 6 2 3 8 5 4 1 2 6 (by decide)).trans nineJointBase7_0_1
theorem nineAdjacentFlag7_0_9 : nineAdjacentPossible [7,0,1,6,2,3,8,5,4]=false := (nineAdjacentPossible_leaf_perm 7 0 1 6 2 3 8 5 4 1 2 6 (by decide)).trans nineAdjacentBase7_0_1
theorem nineSequentialFlag7_0_9 : nineSequentialPossible [7,0,1,6,2,3,8,5,4]=false := (nineSequentialPossible_leaf_perm 7 0 1 6 2 3 8 5 4 1 2 6 (by decide)).trans nineSequentialBase7_0_1
theorem nineJointFlag7_0_10 : nineJointPossible [7,0,6,1,2,3,8,5,4]=false := (nineJointPossible_leaf_perm 7 0 6 1 2 3 8 5 4 1 2 6 (by decide)).trans nineJointBase7_0_1
theorem nineAdjacentFlag7_0_10 : nineAdjacentPossible [7,0,6,1,2,3,8,5,4]=false := (nineAdjacentPossible_leaf_perm 7 0 6 1 2 3 8 5 4 1 2 6 (by decide)).trans nineAdjacentBase7_0_1
theorem nineSequentialFlag7_0_10 : nineSequentialPossible [7,0,6,1,2,3,8,5,4]=false := (nineSequentialPossible_leaf_perm 7 0 6 1 2 3 8 5 4 1 2 6 (by decide)).trans nineSequentialBase7_0_1
theorem nineJointFlag7_0_11 : nineJointPossible [7,0,6,2,1,3,8,5,4]=false := (nineJointPossible_leaf_perm 7 0 6 2 1 3 8 5 4 1 2 6 (by decide)).trans nineJointBase7_0_1
theorem nineAdjacentFlag7_0_11 : nineAdjacentPossible [7,0,6,2,1,3,8,5,4]=false := (nineAdjacentPossible_leaf_perm 7 0 6 2 1 3 8 5 4 1 2 6 (by decide)).trans nineAdjacentBase7_0_1
theorem nineSequentialFlag7_0_11 : nineSequentialPossible [7,0,6,2,1,3,8,5,4]=false := (nineSequentialPossible_leaf_perm 7 0 6 2 1 3 8 5 4 1 2 6 (by decide)).trans nineSequentialBase7_0_1
theorem nineJointFlag7_0_12 : nineJointPossible [7,0,3,4,5,8,1,2,6]=false := (nineJointPossible_leaf_perm 7 0 3 4 5 8 1 2 6 3 4 5 (by decide)).trans nineJointBase7_0_2
theorem nineAdjacentFlag7_0_12 : nineAdjacentPossible [7,0,3,4,5,8,1,2,6]=false := (nineAdjacentPossible_leaf_perm 7 0 3 4 5 8 1 2 6 3 4 5 (by decide)).trans nineAdjacentBase7_0_2
theorem nineSequentialFlag7_0_12 : nineSequentialPossible [7,0,3,4,5,8,1,2,6]=false := (nineSequentialPossible_leaf_perm 7 0 3 4 5 8 1 2 6 3 4 5 (by decide)).trans nineSequentialBase7_0_2
theorem nineJointFlag7_0_13 : nineJointPossible [7,0,3,4,5,1,8,6,2]=false := (nineJointPossible_leaf_perm 7 0 3 4 5 1 8 6 2 3 4 5 (by decide)).trans nineJointBase7_0_3
theorem nineAdjacentFlag7_0_13 : nineAdjacentPossible [7,0,3,4,5,1,8,6,2]=false := (nineAdjacentPossible_leaf_perm 7 0 3 4 5 1 8 6 2 3 4 5 (by decide)).trans nineAdjacentBase7_0_3
theorem nineSequentialFlag7_0_13 : nineSequentialPossible [7,0,3,4,5,1,8,6,2]=false := (nineSequentialPossible_leaf_perm 7 0 3 4 5 1 8 6 2 3 4 5 (by decide)).trans nineSequentialBase7_0_3
theorem nineJointFlag7_0_14 : nineJointPossible [7,0,4,3,5,8,1,2,6]=false := (nineJointPossible_leaf_perm 7 0 4 3 5 8 1 2 6 3 4 5 (by decide)).trans nineJointBase7_0_2
theorem nineAdjacentFlag7_0_14 : nineAdjacentPossible [7,0,4,3,5,8,1,2,6]=false := (nineAdjacentPossible_leaf_perm 7 0 4 3 5 8 1 2 6 3 4 5 (by decide)).trans nineAdjacentBase7_0_2
theorem nineSequentialFlag7_0_14 : nineSequentialPossible [7,0,4,3,5,8,1,2,6]=false := (nineSequentialPossible_leaf_perm 7 0 4 3 5 8 1 2 6 3 4 5 (by decide)).trans nineSequentialBase7_0_2
theorem nineJointFlag7_0_15 : nineJointPossible [7,0,4,3,5,1,8,6,2]=false := (nineJointPossible_leaf_perm 7 0 4 3 5 1 8 6 2 3 4 5 (by decide)).trans nineJointBase7_0_3
theorem nineAdjacentFlag7_0_15 : nineAdjacentPossible [7,0,4,3,5,1,8,6,2]=false := (nineAdjacentPossible_leaf_perm 7 0 4 3 5 1 8 6 2 3 4 5 (by decide)).trans nineAdjacentBase7_0_3
theorem nineSequentialFlag7_0_15 : nineSequentialPossible [7,0,4,3,5,1,8,6,2]=false := (nineSequentialPossible_leaf_perm 7 0 4 3 5 1 8 6 2 3 4 5 (by decide)).trans nineSequentialBase7_0_3
theorem nineJointFlag7_0_16 : nineJointPossible [7,0,4,5,3,8,1,2,6]=false := (nineJointPossible_leaf_perm 7 0 4 5 3 8 1 2 6 3 4 5 (by decide)).trans nineJointBase7_0_2
theorem nineAdjacentFlag7_0_16 : nineAdjacentPossible [7,0,4,5,3,8,1,2,6]=false := (nineAdjacentPossible_leaf_perm 7 0 4 5 3 8 1 2 6 3 4 5 (by decide)).trans nineAdjacentBase7_0_2
theorem nineSequentialFlag7_0_16 : nineSequentialPossible [7,0,4,5,3,8,1,2,6]=false := (nineSequentialPossible_leaf_perm 7 0 4 5 3 8 1 2 6 3 4 5 (by decide)).trans nineSequentialBase7_0_2
theorem nineJointFlag7_0_17 : nineJointPossible [7,0,4,5,3,1,8,6,2]=false := (nineJointPossible_leaf_perm 7 0 4 5 3 1 8 6 2 3 4 5 (by decide)).trans nineJointBase7_0_3
theorem nineAdjacentFlag7_0_17 : nineAdjacentPossible [7,0,4,5,3,1,8,6,2]=false := (nineAdjacentPossible_leaf_perm 7 0 4 5 3 1 8 6 2 3 4 5 (by decide)).trans nineAdjacentBase7_0_3
theorem nineSequentialFlag7_0_17 : nineSequentialPossible [7,0,4,5,3,1,8,6,2]=false := (nineSequentialPossible_leaf_perm 7 0 4 5 3 1 8 6 2 3 4 5 (by decide)).trans nineSequentialBase7_0_3
theorem nineJointFlag7_0_18 : nineJointPossible [7,0,3,5,4,8,1,2,6]=false := (nineJointPossible_leaf_perm 7 0 3 5 4 8 1 2 6 3 4 5 (by decide)).trans nineJointBase7_0_2
theorem nineAdjacentFlag7_0_18 : nineAdjacentPossible [7,0,3,5,4,8,1,2,6]=false := (nineAdjacentPossible_leaf_perm 7 0 3 5 4 8 1 2 6 3 4 5 (by decide)).trans nineAdjacentBase7_0_2
theorem nineSequentialFlag7_0_18 : nineSequentialPossible [7,0,3,5,4,8,1,2,6]=false := (nineSequentialPossible_leaf_perm 7 0 3 5 4 8 1 2 6 3 4 5 (by decide)).trans nineSequentialBase7_0_2
theorem nineJointFlag7_0_19 : nineJointPossible [7,0,3,5,4,1,8,6,2]=false := (nineJointPossible_leaf_perm 7 0 3 5 4 1 8 6 2 3 4 5 (by decide)).trans nineJointBase7_0_3
theorem nineAdjacentFlag7_0_19 : nineAdjacentPossible [7,0,3,5,4,1,8,6,2]=false := (nineAdjacentPossible_leaf_perm 7 0 3 5 4 1 8 6 2 3 4 5 (by decide)).trans nineAdjacentBase7_0_3
theorem nineSequentialFlag7_0_19 : nineSequentialPossible [7,0,3,5,4,1,8,6,2]=false := (nineSequentialPossible_leaf_perm 7 0 3 5 4 1 8 6 2 3 4 5 (by decide)).trans nineSequentialBase7_0_3
theorem nineJointFlag7_0_20 : nineJointPossible [7,0,5,3,4,8,1,2,6]=false := (nineJointPossible_leaf_perm 7 0 5 3 4 8 1 2 6 3 4 5 (by decide)).trans nineJointBase7_0_2
theorem nineAdjacentFlag7_0_20 : nineAdjacentPossible [7,0,5,3,4,8,1,2,6]=false := (nineAdjacentPossible_leaf_perm 7 0 5 3 4 8 1 2 6 3 4 5 (by decide)).trans nineAdjacentBase7_0_2
theorem nineSequentialFlag7_0_20 : nineSequentialPossible [7,0,5,3,4,8,1,2,6]=false := (nineSequentialPossible_leaf_perm 7 0 5 3 4 8 1 2 6 3 4 5 (by decide)).trans nineSequentialBase7_0_2
theorem nineJointFlag7_0_21 : nineJointPossible [7,0,5,3,4,1,8,6,2]=false := (nineJointPossible_leaf_perm 7 0 5 3 4 1 8 6 2 3 4 5 (by decide)).trans nineJointBase7_0_3
theorem nineAdjacentFlag7_0_21 : nineAdjacentPossible [7,0,5,3,4,1,8,6,2]=false := (nineAdjacentPossible_leaf_perm 7 0 5 3 4 1 8 6 2 3 4 5 (by decide)).trans nineAdjacentBase7_0_3
theorem nineSequentialFlag7_0_21 : nineSequentialPossible [7,0,5,3,4,1,8,6,2]=false := (nineSequentialPossible_leaf_perm 7 0 5 3 4 1 8 6 2 3 4 5 (by decide)).trans nineSequentialBase7_0_3
theorem nineJointFlag7_0_22 : nineJointPossible [7,0,5,4,3,8,1,2,6]=false := (nineJointPossible_leaf_perm 7 0 5 4 3 8 1 2 6 3 4 5 (by decide)).trans nineJointBase7_0_2
theorem nineAdjacentFlag7_0_22 : nineAdjacentPossible [7,0,5,4,3,8,1,2,6]=false := (nineAdjacentPossible_leaf_perm 7 0 5 4 3 8 1 2 6 3 4 5 (by decide)).trans nineAdjacentBase7_0_2
theorem nineSequentialFlag7_0_22 : nineSequentialPossible [7,0,5,4,3,8,1,2,6]=false := (nineSequentialPossible_leaf_perm 7 0 5 4 3 8 1 2 6 3 4 5 (by decide)).trans nineSequentialBase7_0_2
theorem nineJointFlag7_0_23 : nineJointPossible [7,0,5,4,3,1,8,6,2]=false := (nineJointPossible_leaf_perm 7 0 5 4 3 1 8 6 2 3 4 5 (by decide)).trans nineJointBase7_0_3
theorem nineAdjacentFlag7_0_23 : nineAdjacentPossible [7,0,5,4,3,1,8,6,2]=false := (nineAdjacentPossible_leaf_perm 7 0 5 4 3 1 8 6 2 3 4 5 (by decide)).trans nineAdjacentBase7_0_3
theorem nineSequentialFlag7_0_23 : nineSequentialPossible [7,0,5,4,3,1,8,6,2]=false := (nineSequentialPossible_leaf_perm 7 0 5 4 3 1 8 6 2 3 4 5 (by decide)).trans nineSequentialBase7_0_3

end ExactPath.TipGap.Finite
