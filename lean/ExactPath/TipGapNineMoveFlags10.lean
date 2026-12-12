import ExactPath.TipGapNinePair10
import ExactPath.TipGapNineMoveFastCheck

namespace ExactPath.TipGap.Finite
set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option Elab.async false

theorem nineJointFlag1_0_0 : nineJointPossible [1,0,3,5,6,7,8,4,2]=false := by decide +kernel
theorem nineAdjacentFlag1_0_0 : nineAdjacentPossible [1,0,3,5,6,7,8,4,2]=false := by decide +kernel
theorem nineSequentialFlag1_0_0 : nineSequentialPossible [1,0,3,5,6,7,8,4,2]=false := by decide +kernel
theorem nineJointFlag1_0_1 : nineJointPossible [1,0,5,3,6,7,8,4,2]=false := by decide +kernel
theorem nineAdjacentFlag1_0_1 : nineAdjacentPossible [1,0,5,3,6,7,8,4,2]=false := by decide +kernel
theorem nineSequentialFlag1_0_1 : nineSequentialPossible [1,0,5,3,6,7,8,4,2]=false := by decide +kernel
theorem nineJointFlag1_0_2 : nineJointPossible [1,0,5,6,3,7,8,4,2]=false := by decide +kernel
theorem nineAdjacentFlag1_0_2 : nineAdjacentPossible [1,0,5,6,3,7,8,4,2]=false := by decide +kernel
theorem nineSequentialFlag1_0_2 : nineSequentialPossible [1,0,5,6,3,7,8,4,2]=false := by decide +kernel
theorem nineJointFlag1_0_3 : nineJointPossible [1,0,3,6,5,7,8,4,2]=false := by decide +kernel
theorem nineAdjacentFlag1_0_3 : nineAdjacentPossible [1,0,3,6,5,7,8,4,2]=false := by decide +kernel
theorem nineSequentialFlag1_0_3 : nineSequentialPossible [1,0,3,6,5,7,8,4,2]=false := by decide +kernel
theorem nineJointFlag1_0_4 : nineJointPossible [1,0,6,3,5,7,8,4,2]=false := by decide +kernel
theorem nineAdjacentFlag1_0_4 : nineAdjacentPossible [1,0,6,3,5,7,8,4,2]=false := by decide +kernel
theorem nineSequentialFlag1_0_4 : nineSequentialPossible [1,0,6,3,5,7,8,4,2]=false := by decide +kernel
theorem nineJointFlag1_0_5 : nineJointPossible [1,0,6,5,3,7,8,4,2]=false := by decide +kernel
theorem nineAdjacentFlag1_0_5 : nineAdjacentPossible [1,0,6,5,3,7,8,4,2]=false := by decide +kernel
theorem nineSequentialFlag1_0_5 : nineSequentialPossible [1,0,6,5,3,7,8,4,2]=false := by decide +kernel
theorem nineJointFlag1_0_6 : nineJointPossible [1,0,3,5,6,8,7,2,4]=false := by decide +kernel
theorem nineAdjacentFlag1_0_6 : nineAdjacentPossible [1,0,3,5,6,8,7,2,4]=false := by decide +kernel
theorem nineSequentialFlag1_0_6 : nineSequentialPossible [1,0,3,5,6,8,7,2,4]=false := by decide +kernel
theorem nineJointFlag1_0_7 : nineJointPossible [1,0,5,3,6,8,7,2,4]=false := by decide +kernel
theorem nineAdjacentFlag1_0_7 : nineAdjacentPossible [1,0,5,3,6,8,7,2,4]=false := by decide +kernel
theorem nineSequentialFlag1_0_7 : nineSequentialPossible [1,0,5,3,6,8,7,2,4]=false := by decide +kernel
theorem nineJointFlag1_0_8 : nineJointPossible [1,0,5,6,3,8,7,2,4]=false := by decide +kernel
theorem nineAdjacentFlag1_0_8 : nineAdjacentPossible [1,0,5,6,3,8,7,2,4]=false := by decide +kernel
theorem nineSequentialFlag1_0_8 : nineSequentialPossible [1,0,5,6,3,8,7,2,4]=false := by decide +kernel
theorem nineJointFlag1_0_9 : nineJointPossible [1,0,3,6,5,8,7,2,4]=false := by decide +kernel
theorem nineAdjacentFlag1_0_9 : nineAdjacentPossible [1,0,3,6,5,8,7,2,4]=false := by decide +kernel
theorem nineSequentialFlag1_0_9 : nineSequentialPossible [1,0,3,6,5,8,7,2,4]=false := by decide +kernel
theorem nineJointFlag1_0_10 : nineJointPossible [1,0,6,3,5,8,7,2,4]=false := by decide +kernel
theorem nineAdjacentFlag1_0_10 : nineAdjacentPossible [1,0,6,3,5,8,7,2,4]=false := by decide +kernel
theorem nineSequentialFlag1_0_10 : nineSequentialPossible [1,0,6,3,5,8,7,2,4]=false := by decide +kernel
theorem nineJointFlag1_0_11 : nineJointPossible [1,0,6,5,3,8,7,2,4]=false := by decide +kernel
theorem nineAdjacentFlag1_0_11 : nineAdjacentPossible [1,0,6,5,3,8,7,2,4]=false := by decide +kernel
theorem nineSequentialFlag1_0_11 : nineSequentialPossible [1,0,6,5,3,8,7,2,4]=false := by decide +kernel

end ExactPath.TipGap.Finite
