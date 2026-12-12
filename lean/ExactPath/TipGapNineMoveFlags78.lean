import ExactPath.TipGapNinePair78
import ExactPath.TipGapNineMoveFastCheck
import ExactPath.TipGapNineTwinSymmetry

namespace ExactPath.TipGap.Finite
set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option Elab.async false

theorem nineJointBase7_8_0 : nineJointPossible [7,8,2,3,5,1,0,4,6]=false := by decide +kernel
theorem nineAdjacentBase7_8_0 : nineAdjacentPossible [7,8,2,3,5,1,0,4,6]=false := by decide +kernel
theorem nineSequentialBase7_8_0 : nineSequentialPossible [7,8,2,3,5,1,0,4,6]=false := by decide +kernel
theorem nineJointBase7_8_1 : nineJointPossible [7,8,2,3,5,0,1,6,4]=false := by decide +kernel
theorem nineAdjacentBase7_8_1 : nineAdjacentPossible [7,8,2,3,5,0,1,6,4]=false := by decide +kernel
theorem nineSequentialBase7_8_1 : nineSequentialPossible [7,8,2,3,5,0,1,6,4]=false := by decide +kernel
theorem nineJointFlag7_8_0 : nineJointPossible [7,8,2,3,5,1,0,4,6]=false := (nineJointPossible_leaf_perm 7 8 2 3 5 1 0 4 6 2 3 5 (by decide)).trans nineJointBase7_8_0
theorem nineAdjacentFlag7_8_0 : nineAdjacentPossible [7,8,2,3,5,1,0,4,6]=false := (nineAdjacentPossible_leaf_perm 7 8 2 3 5 1 0 4 6 2 3 5 (by decide)).trans nineAdjacentBase7_8_0
theorem nineSequentialFlag7_8_0 : nineSequentialPossible [7,8,2,3,5,1,0,4,6]=false := (nineSequentialPossible_leaf_perm 7 8 2 3 5 1 0 4 6 2 3 5 (by decide)).trans nineSequentialBase7_8_0
theorem nineJointFlag7_8_1 : nineJointPossible [7,8,3,2,5,1,0,4,6]=false := (nineJointPossible_leaf_perm 7 8 3 2 5 1 0 4 6 2 3 5 (by decide)).trans nineJointBase7_8_0
theorem nineAdjacentFlag7_8_1 : nineAdjacentPossible [7,8,3,2,5,1,0,4,6]=false := (nineAdjacentPossible_leaf_perm 7 8 3 2 5 1 0 4 6 2 3 5 (by decide)).trans nineAdjacentBase7_8_0
theorem nineSequentialFlag7_8_1 : nineSequentialPossible [7,8,3,2,5,1,0,4,6]=false := (nineSequentialPossible_leaf_perm 7 8 3 2 5 1 0 4 6 2 3 5 (by decide)).trans nineSequentialBase7_8_0
theorem nineJointFlag7_8_2 : nineJointPossible [7,8,3,5,2,1,0,4,6]=false := (nineJointPossible_leaf_perm 7 8 3 5 2 1 0 4 6 2 3 5 (by decide)).trans nineJointBase7_8_0
theorem nineAdjacentFlag7_8_2 : nineAdjacentPossible [7,8,3,5,2,1,0,4,6]=false := (nineAdjacentPossible_leaf_perm 7 8 3 5 2 1 0 4 6 2 3 5 (by decide)).trans nineAdjacentBase7_8_0
theorem nineSequentialFlag7_8_2 : nineSequentialPossible [7,8,3,5,2,1,0,4,6]=false := (nineSequentialPossible_leaf_perm 7 8 3 5 2 1 0 4 6 2 3 5 (by decide)).trans nineSequentialBase7_8_0
theorem nineJointFlag7_8_3 : nineJointPossible [7,8,2,5,3,1,0,4,6]=false := (nineJointPossible_leaf_perm 7 8 2 5 3 1 0 4 6 2 3 5 (by decide)).trans nineJointBase7_8_0
theorem nineAdjacentFlag7_8_3 : nineAdjacentPossible [7,8,2,5,3,1,0,4,6]=false := (nineAdjacentPossible_leaf_perm 7 8 2 5 3 1 0 4 6 2 3 5 (by decide)).trans nineAdjacentBase7_8_0
theorem nineSequentialFlag7_8_3 : nineSequentialPossible [7,8,2,5,3,1,0,4,6]=false := (nineSequentialPossible_leaf_perm 7 8 2 5 3 1 0 4 6 2 3 5 (by decide)).trans nineSequentialBase7_8_0
theorem nineJointFlag7_8_4 : nineJointPossible [7,8,5,2,3,1,0,4,6]=false := (nineJointPossible_leaf_perm 7 8 5 2 3 1 0 4 6 2 3 5 (by decide)).trans nineJointBase7_8_0
theorem nineAdjacentFlag7_8_4 : nineAdjacentPossible [7,8,5,2,3,1,0,4,6]=false := (nineAdjacentPossible_leaf_perm 7 8 5 2 3 1 0 4 6 2 3 5 (by decide)).trans nineAdjacentBase7_8_0
theorem nineSequentialFlag7_8_4 : nineSequentialPossible [7,8,5,2,3,1,0,4,6]=false := (nineSequentialPossible_leaf_perm 7 8 5 2 3 1 0 4 6 2 3 5 (by decide)).trans nineSequentialBase7_8_0
theorem nineJointFlag7_8_5 : nineJointPossible [7,8,5,3,2,1,0,4,6]=false := (nineJointPossible_leaf_perm 7 8 5 3 2 1 0 4 6 2 3 5 (by decide)).trans nineJointBase7_8_0
theorem nineAdjacentFlag7_8_5 : nineAdjacentPossible [7,8,5,3,2,1,0,4,6]=false := (nineAdjacentPossible_leaf_perm 7 8 5 3 2 1 0 4 6 2 3 5 (by decide)).trans nineAdjacentBase7_8_0
theorem nineSequentialFlag7_8_5 : nineSequentialPossible [7,8,5,3,2,1,0,4,6]=false := (nineSequentialPossible_leaf_perm 7 8 5 3 2 1 0 4 6 2 3 5 (by decide)).trans nineSequentialBase7_8_0
theorem nineJointFlag7_8_6 : nineJointPossible [7,8,2,3,5,0,1,6,4]=false := (nineJointPossible_leaf_perm 7 8 2 3 5 0 1 6 4 2 3 5 (by decide)).trans nineJointBase7_8_1
theorem nineAdjacentFlag7_8_6 : nineAdjacentPossible [7,8,2,3,5,0,1,6,4]=false := (nineAdjacentPossible_leaf_perm 7 8 2 3 5 0 1 6 4 2 3 5 (by decide)).trans nineAdjacentBase7_8_1
theorem nineSequentialFlag7_8_6 : nineSequentialPossible [7,8,2,3,5,0,1,6,4]=false := (nineSequentialPossible_leaf_perm 7 8 2 3 5 0 1 6 4 2 3 5 (by decide)).trans nineSequentialBase7_8_1
theorem nineJointFlag7_8_7 : nineJointPossible [7,8,3,2,5,0,1,6,4]=false := (nineJointPossible_leaf_perm 7 8 3 2 5 0 1 6 4 2 3 5 (by decide)).trans nineJointBase7_8_1
theorem nineAdjacentFlag7_8_7 : nineAdjacentPossible [7,8,3,2,5,0,1,6,4]=false := (nineAdjacentPossible_leaf_perm 7 8 3 2 5 0 1 6 4 2 3 5 (by decide)).trans nineAdjacentBase7_8_1
theorem nineSequentialFlag7_8_7 : nineSequentialPossible [7,8,3,2,5,0,1,6,4]=false := (nineSequentialPossible_leaf_perm 7 8 3 2 5 0 1 6 4 2 3 5 (by decide)).trans nineSequentialBase7_8_1
theorem nineJointFlag7_8_8 : nineJointPossible [7,8,3,5,2,0,1,6,4]=false := (nineJointPossible_leaf_perm 7 8 3 5 2 0 1 6 4 2 3 5 (by decide)).trans nineJointBase7_8_1
theorem nineAdjacentFlag7_8_8 : nineAdjacentPossible [7,8,3,5,2,0,1,6,4]=false := (nineAdjacentPossible_leaf_perm 7 8 3 5 2 0 1 6 4 2 3 5 (by decide)).trans nineAdjacentBase7_8_1
theorem nineSequentialFlag7_8_8 : nineSequentialPossible [7,8,3,5,2,0,1,6,4]=false := (nineSequentialPossible_leaf_perm 7 8 3 5 2 0 1 6 4 2 3 5 (by decide)).trans nineSequentialBase7_8_1
theorem nineJointFlag7_8_9 : nineJointPossible [7,8,2,5,3,0,1,6,4]=false := (nineJointPossible_leaf_perm 7 8 2 5 3 0 1 6 4 2 3 5 (by decide)).trans nineJointBase7_8_1
theorem nineAdjacentFlag7_8_9 : nineAdjacentPossible [7,8,2,5,3,0,1,6,4]=false := (nineAdjacentPossible_leaf_perm 7 8 2 5 3 0 1 6 4 2 3 5 (by decide)).trans nineAdjacentBase7_8_1
theorem nineSequentialFlag7_8_9 : nineSequentialPossible [7,8,2,5,3,0,1,6,4]=false := (nineSequentialPossible_leaf_perm 7 8 2 5 3 0 1 6 4 2 3 5 (by decide)).trans nineSequentialBase7_8_1
theorem nineJointFlag7_8_10 : nineJointPossible [7,8,5,2,3,0,1,6,4]=false := (nineJointPossible_leaf_perm 7 8 5 2 3 0 1 6 4 2 3 5 (by decide)).trans nineJointBase7_8_1
theorem nineAdjacentFlag7_8_10 : nineAdjacentPossible [7,8,5,2,3,0,1,6,4]=false := (nineAdjacentPossible_leaf_perm 7 8 5 2 3 0 1 6 4 2 3 5 (by decide)).trans nineAdjacentBase7_8_1
theorem nineSequentialFlag7_8_10 : nineSequentialPossible [7,8,5,2,3,0,1,6,4]=false := (nineSequentialPossible_leaf_perm 7 8 5 2 3 0 1 6 4 2 3 5 (by decide)).trans nineSequentialBase7_8_1
theorem nineJointFlag7_8_11 : nineJointPossible [7,8,5,3,2,0,1,6,4]=false := (nineJointPossible_leaf_perm 7 8 5 3 2 0 1 6 4 2 3 5 (by decide)).trans nineJointBase7_8_1
theorem nineAdjacentFlag7_8_11 : nineAdjacentPossible [7,8,5,3,2,0,1,6,4]=false := (nineAdjacentPossible_leaf_perm 7 8 5 3 2 0 1 6 4 2 3 5 (by decide)).trans nineAdjacentBase7_8_1
theorem nineSequentialFlag7_8_11 : nineSequentialPossible [7,8,5,3,2,0,1,6,4]=false := (nineSequentialPossible_leaf_perm 7 8 5 3 2 0 1 6 4 2 3 5 (by decide)).trans nineSequentialBase7_8_1

end ExactPath.TipGap.Finite
