import ExactPath.TipGapNinePair71
import ExactPath.TipGapNineMoveFastCheck
import ExactPath.TipGapNineTwinSymmetry

namespace ExactPath.TipGap.Finite
set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option Elab.async false

theorem nineJointBase7_1_0 : nineJointPossible [7,1,2,4,6,5,8,3,0]=true := by decide +kernel
theorem nineAdjacentBase7_1_0 : nineAdjacentPossible [7,1,2,4,6,5,8,3,0]=false := by decide +kernel
theorem nineSequentialBase7_1_0 : nineSequentialPossible [7,1,2,4,6,5,8,3,0]=true := by decide +kernel
theorem nineJointBase7_1_1 : nineJointPossible [7,1,2,4,6,8,5,0,3]=false := by decide +kernel
theorem nineAdjacentBase7_1_1 : nineAdjacentPossible [7,1,2,4,6,8,5,0,3]=false := by decide +kernel
theorem nineSequentialBase7_1_1 : nineSequentialPossible [7,1,2,4,6,8,5,0,3]=false := by decide +kernel
theorem nineJointFlag7_1_0 : nineJointPossible [7,1,2,4,6,5,8,3,0]=true := (nineJointPossible_leaf_perm 7 1 2 4 6 5 8 3 0 2 4 6 (by decide)).trans nineJointBase7_1_0
theorem nineAdjacentFlag7_1_0 : nineAdjacentPossible [7,1,2,4,6,5,8,3,0]=false := (nineAdjacentPossible_leaf_perm 7 1 2 4 6 5 8 3 0 2 4 6 (by decide)).trans nineAdjacentBase7_1_0
theorem nineSequentialFlag7_1_0 : nineSequentialPossible [7,1,2,4,6,5,8,3,0]=true := (nineSequentialPossible_leaf_perm 7 1 2 4 6 5 8 3 0 2 4 6 (by decide)).trans nineSequentialBase7_1_0
theorem nineJointFlag7_1_1 : nineJointPossible [7,1,4,2,6,5,8,3,0]=true := (nineJointPossible_leaf_perm 7 1 4 2 6 5 8 3 0 2 4 6 (by decide)).trans nineJointBase7_1_0
theorem nineAdjacentFlag7_1_1 : nineAdjacentPossible [7,1,4,2,6,5,8,3,0]=false := (nineAdjacentPossible_leaf_perm 7 1 4 2 6 5 8 3 0 2 4 6 (by decide)).trans nineAdjacentBase7_1_0
theorem nineSequentialFlag7_1_1 : nineSequentialPossible [7,1,4,2,6,5,8,3,0]=true := (nineSequentialPossible_leaf_perm 7 1 4 2 6 5 8 3 0 2 4 6 (by decide)).trans nineSequentialBase7_1_0
theorem nineJointFlag7_1_2 : nineJointPossible [7,1,4,6,2,5,8,3,0]=true := (nineJointPossible_leaf_perm 7 1 4 6 2 5 8 3 0 2 4 6 (by decide)).trans nineJointBase7_1_0
theorem nineAdjacentFlag7_1_2 : nineAdjacentPossible [7,1,4,6,2,5,8,3,0]=false := (nineAdjacentPossible_leaf_perm 7 1 4 6 2 5 8 3 0 2 4 6 (by decide)).trans nineAdjacentBase7_1_0
theorem nineSequentialFlag7_1_2 : nineSequentialPossible [7,1,4,6,2,5,8,3,0]=true := (nineSequentialPossible_leaf_perm 7 1 4 6 2 5 8 3 0 2 4 6 (by decide)).trans nineSequentialBase7_1_0
theorem nineJointFlag7_1_3 : nineJointPossible [7,1,2,6,4,5,8,3,0]=true := (nineJointPossible_leaf_perm 7 1 2 6 4 5 8 3 0 2 4 6 (by decide)).trans nineJointBase7_1_0
theorem nineAdjacentFlag7_1_3 : nineAdjacentPossible [7,1,2,6,4,5,8,3,0]=false := (nineAdjacentPossible_leaf_perm 7 1 2 6 4 5 8 3 0 2 4 6 (by decide)).trans nineAdjacentBase7_1_0
theorem nineSequentialFlag7_1_3 : nineSequentialPossible [7,1,2,6,4,5,8,3,0]=true := (nineSequentialPossible_leaf_perm 7 1 2 6 4 5 8 3 0 2 4 6 (by decide)).trans nineSequentialBase7_1_0
theorem nineJointFlag7_1_4 : nineJointPossible [7,1,6,2,4,5,8,3,0]=true := (nineJointPossible_leaf_perm 7 1 6 2 4 5 8 3 0 2 4 6 (by decide)).trans nineJointBase7_1_0
theorem nineAdjacentFlag7_1_4 : nineAdjacentPossible [7,1,6,2,4,5,8,3,0]=false := (nineAdjacentPossible_leaf_perm 7 1 6 2 4 5 8 3 0 2 4 6 (by decide)).trans nineAdjacentBase7_1_0
theorem nineSequentialFlag7_1_4 : nineSequentialPossible [7,1,6,2,4,5,8,3,0]=true := (nineSequentialPossible_leaf_perm 7 1 6 2 4 5 8 3 0 2 4 6 (by decide)).trans nineSequentialBase7_1_0
theorem nineJointFlag7_1_5 : nineJointPossible [7,1,6,4,2,5,8,3,0]=true := (nineJointPossible_leaf_perm 7 1 6 4 2 5 8 3 0 2 4 6 (by decide)).trans nineJointBase7_1_0
theorem nineAdjacentFlag7_1_5 : nineAdjacentPossible [7,1,6,4,2,5,8,3,0]=false := (nineAdjacentPossible_leaf_perm 7 1 6 4 2 5 8 3 0 2 4 6 (by decide)).trans nineAdjacentBase7_1_0
theorem nineSequentialFlag7_1_5 : nineSequentialPossible [7,1,6,4,2,5,8,3,0]=true := (nineSequentialPossible_leaf_perm 7 1 6 4 2 5 8 3 0 2 4 6 (by decide)).trans nineSequentialBase7_1_0
theorem nineJointFlag7_1_6 : nineJointPossible [7,1,2,4,6,8,5,0,3]=false := (nineJointPossible_leaf_perm 7 1 2 4 6 8 5 0 3 2 4 6 (by decide)).trans nineJointBase7_1_1
theorem nineAdjacentFlag7_1_6 : nineAdjacentPossible [7,1,2,4,6,8,5,0,3]=false := (nineAdjacentPossible_leaf_perm 7 1 2 4 6 8 5 0 3 2 4 6 (by decide)).trans nineAdjacentBase7_1_1
theorem nineSequentialFlag7_1_6 : nineSequentialPossible [7,1,2,4,6,8,5,0,3]=false := (nineSequentialPossible_leaf_perm 7 1 2 4 6 8 5 0 3 2 4 6 (by decide)).trans nineSequentialBase7_1_1
theorem nineJointFlag7_1_7 : nineJointPossible [7,1,4,2,6,8,5,0,3]=false := (nineJointPossible_leaf_perm 7 1 4 2 6 8 5 0 3 2 4 6 (by decide)).trans nineJointBase7_1_1
theorem nineAdjacentFlag7_1_7 : nineAdjacentPossible [7,1,4,2,6,8,5,0,3]=false := (nineAdjacentPossible_leaf_perm 7 1 4 2 6 8 5 0 3 2 4 6 (by decide)).trans nineAdjacentBase7_1_1
theorem nineSequentialFlag7_1_7 : nineSequentialPossible [7,1,4,2,6,8,5,0,3]=false := (nineSequentialPossible_leaf_perm 7 1 4 2 6 8 5 0 3 2 4 6 (by decide)).trans nineSequentialBase7_1_1
theorem nineJointFlag7_1_8 : nineJointPossible [7,1,4,6,2,8,5,0,3]=false := (nineJointPossible_leaf_perm 7 1 4 6 2 8 5 0 3 2 4 6 (by decide)).trans nineJointBase7_1_1
theorem nineAdjacentFlag7_1_8 : nineAdjacentPossible [7,1,4,6,2,8,5,0,3]=false := (nineAdjacentPossible_leaf_perm 7 1 4 6 2 8 5 0 3 2 4 6 (by decide)).trans nineAdjacentBase7_1_1
theorem nineSequentialFlag7_1_8 : nineSequentialPossible [7,1,4,6,2,8,5,0,3]=false := (nineSequentialPossible_leaf_perm 7 1 4 6 2 8 5 0 3 2 4 6 (by decide)).trans nineSequentialBase7_1_1
theorem nineJointFlag7_1_9 : nineJointPossible [7,1,2,6,4,8,5,0,3]=false := (nineJointPossible_leaf_perm 7 1 2 6 4 8 5 0 3 2 4 6 (by decide)).trans nineJointBase7_1_1
theorem nineAdjacentFlag7_1_9 : nineAdjacentPossible [7,1,2,6,4,8,5,0,3]=false := (nineAdjacentPossible_leaf_perm 7 1 2 6 4 8 5 0 3 2 4 6 (by decide)).trans nineAdjacentBase7_1_1
theorem nineSequentialFlag7_1_9 : nineSequentialPossible [7,1,2,6,4,8,5,0,3]=false := (nineSequentialPossible_leaf_perm 7 1 2 6 4 8 5 0 3 2 4 6 (by decide)).trans nineSequentialBase7_1_1
theorem nineJointFlag7_1_10 : nineJointPossible [7,1,6,2,4,8,5,0,3]=false := (nineJointPossible_leaf_perm 7 1 6 2 4 8 5 0 3 2 4 6 (by decide)).trans nineJointBase7_1_1
theorem nineAdjacentFlag7_1_10 : nineAdjacentPossible [7,1,6,2,4,8,5,0,3]=false := (nineAdjacentPossible_leaf_perm 7 1 6 2 4 8 5 0 3 2 4 6 (by decide)).trans nineAdjacentBase7_1_1
theorem nineSequentialFlag7_1_10 : nineSequentialPossible [7,1,6,2,4,8,5,0,3]=false := (nineSequentialPossible_leaf_perm 7 1 6 2 4 8 5 0 3 2 4 6 (by decide)).trans nineSequentialBase7_1_1
theorem nineJointFlag7_1_11 : nineJointPossible [7,1,6,4,2,8,5,0,3]=false := (nineJointPossible_leaf_perm 7 1 6 4 2 8 5 0 3 2 4 6 (by decide)).trans nineJointBase7_1_1
theorem nineAdjacentFlag7_1_11 : nineAdjacentPossible [7,1,6,4,2,8,5,0,3]=false := (nineAdjacentPossible_leaf_perm 7 1 6 4 2 8 5 0 3 2 4 6 (by decide)).trans nineAdjacentBase7_1_1
theorem nineSequentialFlag7_1_11 : nineSequentialPossible [7,1,6,4,2,8,5,0,3]=false := (nineSequentialPossible_leaf_perm 7 1 6 4 2 8 5 0 3 2 4 6 (by decide)).trans nineSequentialBase7_1_1

end ExactPath.TipGap.Finite
