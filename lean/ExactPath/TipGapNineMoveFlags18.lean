import ExactPath.TipGapNinePair18
import ExactPath.TipGapNineMoveFastCheck

namespace ExactPath.TipGap.Finite
set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option Elab.async false

theorem nineJointFlag1_8_0 : nineJointPossible [1,8,2,6,7,5,0,3,4]=false := by decide +kernel
theorem nineAdjacentFlag1_8_0 : nineAdjacentPossible [1,8,2,6,7,5,0,3,4]=false := by decide +kernel
theorem nineSequentialFlag1_8_0 : nineSequentialPossible [1,8,2,6,7,5,0,3,4]=false := by decide +kernel
theorem nineJointFlag1_8_1 : nineJointPossible [1,8,6,2,7,5,0,3,4]=false := by decide +kernel
theorem nineAdjacentFlag1_8_1 : nineAdjacentPossible [1,8,6,2,7,5,0,3,4]=false := by decide +kernel
theorem nineSequentialFlag1_8_1 : nineSequentialPossible [1,8,6,2,7,5,0,3,4]=false := by decide +kernel
theorem nineJointFlag1_8_2 : nineJointPossible [1,8,6,7,2,5,0,3,4]=false := by decide +kernel
theorem nineAdjacentFlag1_8_2 : nineAdjacentPossible [1,8,6,7,2,5,0,3,4]=false := by decide +kernel
theorem nineSequentialFlag1_8_2 : nineSequentialPossible [1,8,6,7,2,5,0,3,4]=false := by decide +kernel
theorem nineJointFlag1_8_3 : nineJointPossible [1,8,2,6,7,0,5,4,3]=false := by decide +kernel
theorem nineAdjacentFlag1_8_3 : nineAdjacentPossible [1,8,2,6,7,0,5,4,3]=false := by decide +kernel
theorem nineSequentialFlag1_8_3 : nineSequentialPossible [1,8,2,6,7,0,5,4,3]=false := by decide +kernel
theorem nineJointFlag1_8_4 : nineJointPossible [1,8,6,2,7,0,5,4,3]=false := by decide +kernel
theorem nineAdjacentFlag1_8_4 : nineAdjacentPossible [1,8,6,2,7,0,5,4,3]=false := by decide +kernel
theorem nineSequentialFlag1_8_4 : nineSequentialPossible [1,8,6,2,7,0,5,4,3]=false := by decide +kernel
theorem nineJointFlag1_8_5 : nineJointPossible [1,8,6,7,2,0,5,4,3]=false := by decide +kernel
theorem nineAdjacentFlag1_8_5 : nineAdjacentPossible [1,8,6,7,2,0,5,4,3]=false := by decide +kernel
theorem nineSequentialFlag1_8_5 : nineSequentialPossible [1,8,6,7,2,0,5,4,3]=false := by decide +kernel
theorem nineJointFlag1_8_6 : nineJointPossible [1,8,3,4,5,7,0,2,6]=false := by decide +kernel
theorem nineAdjacentFlag1_8_6 : nineAdjacentPossible [1,8,3,4,5,7,0,2,6]=false := by decide +kernel
theorem nineSequentialFlag1_8_6 : nineSequentialPossible [1,8,3,4,5,7,0,2,6]=false := by decide +kernel
theorem nineJointFlag1_8_7 : nineJointPossible [1,8,3,4,5,0,7,6,2]=false := by decide +kernel
theorem nineAdjacentFlag1_8_7 : nineAdjacentPossible [1,8,3,4,5,0,7,6,2]=false := by decide +kernel
theorem nineSequentialFlag1_8_7 : nineSequentialPossible [1,8,3,4,5,0,7,6,2]=false := by decide +kernel
theorem nineJointFlag1_8_8 : nineJointPossible [1,8,4,3,5,7,0,2,6]=false := by decide +kernel
theorem nineAdjacentFlag1_8_8 : nineAdjacentPossible [1,8,4,3,5,7,0,2,6]=false := by decide +kernel
theorem nineSequentialFlag1_8_8 : nineSequentialPossible [1,8,4,3,5,7,0,2,6]=false := by decide +kernel
theorem nineJointFlag1_8_9 : nineJointPossible [1,8,4,3,5,0,7,6,2]=false := by decide +kernel
theorem nineAdjacentFlag1_8_9 : nineAdjacentPossible [1,8,4,3,5,0,7,6,2]=false := by decide +kernel
theorem nineSequentialFlag1_8_9 : nineSequentialPossible [1,8,4,3,5,0,7,6,2]=false := by decide +kernel
theorem nineJointFlag1_8_10 : nineJointPossible [1,8,4,5,3,7,0,2,6]=false := by decide +kernel
theorem nineAdjacentFlag1_8_10 : nineAdjacentPossible [1,8,4,5,3,7,0,2,6]=false := by decide +kernel
theorem nineSequentialFlag1_8_10 : nineSequentialPossible [1,8,4,5,3,7,0,2,6]=false := by decide +kernel
theorem nineJointFlag1_8_11 : nineJointPossible [1,8,4,5,3,0,7,6,2]=false := by decide +kernel
theorem nineAdjacentFlag1_8_11 : nineAdjacentPossible [1,8,4,5,3,0,7,6,2]=false := by decide +kernel
theorem nineSequentialFlag1_8_11 : nineSequentialPossible [1,8,4,5,3,0,7,6,2]=false := by decide +kernel
theorem nineJointFlag1_8_12 : nineJointPossible [1,8,3,5,4,7,0,2,6]=false := by decide +kernel
theorem nineAdjacentFlag1_8_12 : nineAdjacentPossible [1,8,3,5,4,7,0,2,6]=false := by decide +kernel
theorem nineSequentialFlag1_8_12 : nineSequentialPossible [1,8,3,5,4,7,0,2,6]=false := by decide +kernel
theorem nineJointFlag1_8_13 : nineJointPossible [1,8,3,5,4,0,7,6,2]=false := by decide +kernel
theorem nineAdjacentFlag1_8_13 : nineAdjacentPossible [1,8,3,5,4,0,7,6,2]=false := by decide +kernel
theorem nineSequentialFlag1_8_13 : nineSequentialPossible [1,8,3,5,4,0,7,6,2]=false := by decide +kernel
theorem nineJointFlag1_8_14 : nineJointPossible [1,8,5,3,4,7,0,2,6]=false := by decide +kernel
theorem nineAdjacentFlag1_8_14 : nineAdjacentPossible [1,8,5,3,4,7,0,2,6]=false := by decide +kernel
theorem nineSequentialFlag1_8_14 : nineSequentialPossible [1,8,5,3,4,7,0,2,6]=false := by decide +kernel
theorem nineJointFlag1_8_15 : nineJointPossible [1,8,5,3,4,0,7,6,2]=false := by decide +kernel
theorem nineAdjacentFlag1_8_15 : nineAdjacentPossible [1,8,5,3,4,0,7,6,2]=false := by decide +kernel
theorem nineSequentialFlag1_8_15 : nineSequentialPossible [1,8,5,3,4,0,7,6,2]=false := by decide +kernel
theorem nineJointFlag1_8_16 : nineJointPossible [1,8,5,4,3,7,0,2,6]=false := by decide +kernel
theorem nineAdjacentFlag1_8_16 : nineAdjacentPossible [1,8,5,4,3,7,0,2,6]=false := by decide +kernel
theorem nineSequentialFlag1_8_16 : nineSequentialPossible [1,8,5,4,3,7,0,2,6]=false := by decide +kernel
theorem nineJointFlag1_8_17 : nineJointPossible [1,8,5,4,3,0,7,6,2]=false := by decide +kernel
theorem nineAdjacentFlag1_8_17 : nineAdjacentPossible [1,8,5,4,3,0,7,6,2]=false := by decide +kernel
theorem nineSequentialFlag1_8_17 : nineSequentialPossible [1,8,5,4,3,0,7,6,2]=false := by decide +kernel
theorem nineJointFlag1_8_18 : nineJointPossible [1,8,2,7,6,5,0,3,4]=false := by decide +kernel
theorem nineAdjacentFlag1_8_18 : nineAdjacentPossible [1,8,2,7,6,5,0,3,4]=false := by decide +kernel
theorem nineSequentialFlag1_8_18 : nineSequentialPossible [1,8,2,7,6,5,0,3,4]=false := by decide +kernel
theorem nineJointFlag1_8_19 : nineJointPossible [1,8,7,2,6,5,0,3,4]=false := by decide +kernel
theorem nineAdjacentFlag1_8_19 : nineAdjacentPossible [1,8,7,2,6,5,0,3,4]=false := by decide +kernel
theorem nineSequentialFlag1_8_19 : nineSequentialPossible [1,8,7,2,6,5,0,3,4]=false := by decide +kernel
theorem nineJointFlag1_8_20 : nineJointPossible [1,8,7,6,2,5,0,3,4]=false := by decide +kernel
theorem nineAdjacentFlag1_8_20 : nineAdjacentPossible [1,8,7,6,2,5,0,3,4]=false := by decide +kernel
theorem nineSequentialFlag1_8_20 : nineSequentialPossible [1,8,7,6,2,5,0,3,4]=false := by decide +kernel
theorem nineJointFlag1_8_21 : nineJointPossible [1,8,2,7,6,0,5,4,3]=false := by decide +kernel
theorem nineAdjacentFlag1_8_21 : nineAdjacentPossible [1,8,2,7,6,0,5,4,3]=false := by decide +kernel
theorem nineSequentialFlag1_8_21 : nineSequentialPossible [1,8,2,7,6,0,5,4,3]=false := by decide +kernel
theorem nineJointFlag1_8_22 : nineJointPossible [1,8,7,2,6,0,5,4,3]=false := by decide +kernel
theorem nineAdjacentFlag1_8_22 : nineAdjacentPossible [1,8,7,2,6,0,5,4,3]=false := by decide +kernel
theorem nineSequentialFlag1_8_22 : nineSequentialPossible [1,8,7,2,6,0,5,4,3]=false := by decide +kernel
theorem nineJointFlag1_8_23 : nineJointPossible [1,8,7,6,2,0,5,4,3]=false := by decide +kernel
theorem nineAdjacentFlag1_8_23 : nineAdjacentPossible [1,8,7,6,2,0,5,4,3]=false := by decide +kernel
theorem nineSequentialFlag1_8_23 : nineSequentialPossible [1,8,7,6,2,0,5,4,3]=false := by decide +kernel

end ExactPath.TipGap.Finite
