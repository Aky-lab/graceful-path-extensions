import ExactPath.TipGapNinePair17
import ExactPath.TipGapNineMoveFastCheck

namespace ExactPath.TipGap.Finite
set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option Elab.async false

theorem nineJointFlag1_7_0 : nineJointPossible [1,7,2,4,6,3,0,5,8]=true := by decide +kernel
theorem nineAdjacentFlag1_7_0 : nineAdjacentPossible [1,7,2,4,6,3,0,5,8]=false := by decide +kernel
theorem nineSequentialFlag1_7_0 : nineSequentialPossible [1,7,2,4,6,3,0,5,8]=true := by decide +kernel
theorem nineJointFlag1_7_1 : nineJointPossible [1,7,4,2,6,3,0,5,8]=true := by decide +kernel
theorem nineAdjacentFlag1_7_1 : nineAdjacentPossible [1,7,4,2,6,3,0,5,8]=false := by decide +kernel
theorem nineSequentialFlag1_7_1 : nineSequentialPossible [1,7,4,2,6,3,0,5,8]=true := by decide +kernel
theorem nineJointFlag1_7_2 : nineJointPossible [1,7,4,6,2,3,0,5,8]=true := by decide +kernel
theorem nineAdjacentFlag1_7_2 : nineAdjacentPossible [1,7,4,6,2,3,0,5,8]=false := by decide +kernel
theorem nineSequentialFlag1_7_2 : nineSequentialPossible [1,7,4,6,2,3,0,5,8]=true := by decide +kernel
theorem nineJointFlag1_7_3 : nineJointPossible [1,7,2,6,4,3,0,5,8]=true := by decide +kernel
theorem nineAdjacentFlag1_7_3 : nineAdjacentPossible [1,7,2,6,4,3,0,5,8]=false := by decide +kernel
theorem nineSequentialFlag1_7_3 : nineSequentialPossible [1,7,2,6,4,3,0,5,8]=true := by decide +kernel
theorem nineJointFlag1_7_4 : nineJointPossible [1,7,6,2,4,3,0,5,8]=true := by decide +kernel
theorem nineAdjacentFlag1_7_4 : nineAdjacentPossible [1,7,6,2,4,3,0,5,8]=false := by decide +kernel
theorem nineSequentialFlag1_7_4 : nineSequentialPossible [1,7,6,2,4,3,0,5,8]=true := by decide +kernel
theorem nineJointFlag1_7_5 : nineJointPossible [1,7,6,4,2,3,0,5,8]=true := by decide +kernel
theorem nineAdjacentFlag1_7_5 : nineAdjacentPossible [1,7,6,4,2,3,0,5,8]=false := by decide +kernel
theorem nineSequentialFlag1_7_5 : nineSequentialPossible [1,7,6,4,2,3,0,5,8]=true := by decide +kernel
theorem nineJointFlag1_7_6 : nineJointPossible [1,7,2,4,6,0,3,8,5]=false := by decide +kernel
theorem nineAdjacentFlag1_7_6 : nineAdjacentPossible [1,7,2,4,6,0,3,8,5]=false := by decide +kernel
theorem nineSequentialFlag1_7_6 : nineSequentialPossible [1,7,2,4,6,0,3,8,5]=false := by decide +kernel
theorem nineJointFlag1_7_7 : nineJointPossible [1,7,4,2,6,0,3,8,5]=false := by decide +kernel
theorem nineAdjacentFlag1_7_7 : nineAdjacentPossible [1,7,4,2,6,0,3,8,5]=false := by decide +kernel
theorem nineSequentialFlag1_7_7 : nineSequentialPossible [1,7,4,2,6,0,3,8,5]=false := by decide +kernel
theorem nineJointFlag1_7_8 : nineJointPossible [1,7,4,6,2,0,3,8,5]=false := by decide +kernel
theorem nineAdjacentFlag1_7_8 : nineAdjacentPossible [1,7,4,6,2,0,3,8,5]=false := by decide +kernel
theorem nineSequentialFlag1_7_8 : nineSequentialPossible [1,7,4,6,2,0,3,8,5]=false := by decide +kernel
theorem nineJointFlag1_7_9 : nineJointPossible [1,7,2,6,4,0,3,8,5]=false := by decide +kernel
theorem nineAdjacentFlag1_7_9 : nineAdjacentPossible [1,7,2,6,4,0,3,8,5]=false := by decide +kernel
theorem nineSequentialFlag1_7_9 : nineSequentialPossible [1,7,2,6,4,0,3,8,5]=false := by decide +kernel
theorem nineJointFlag1_7_10 : nineJointPossible [1,7,6,2,4,0,3,8,5]=false := by decide +kernel
theorem nineAdjacentFlag1_7_10 : nineAdjacentPossible [1,7,6,2,4,0,3,8,5]=false := by decide +kernel
theorem nineSequentialFlag1_7_10 : nineSequentialPossible [1,7,6,2,4,0,3,8,5]=false := by decide +kernel
theorem nineJointFlag1_7_11 : nineJointPossible [1,7,6,4,2,0,3,8,5]=false := by decide +kernel
theorem nineAdjacentFlag1_7_11 : nineAdjacentPossible [1,7,6,4,2,0,3,8,5]=false := by decide +kernel
theorem nineSequentialFlag1_7_11 : nineSequentialPossible [1,7,6,4,2,0,3,8,5]=false := by decide +kernel

end ExactPath.TipGap.Finite
