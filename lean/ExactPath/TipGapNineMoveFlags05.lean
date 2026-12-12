import ExactPath.TipGapNinePair05
import ExactPath.TipGapNineMoveFastCheck

namespace ExactPath.TipGap.Finite
set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option Elab.async false

theorem nineJointFlag0_5_0 : nineJointPossible [0,5,6,7,8,3,1,2,4]=false := by decide +kernel
theorem nineAdjacentFlag0_5_0 : nineAdjacentPossible [0,5,6,7,8,3,1,2,4]=false := by decide +kernel
theorem nineSequentialFlag0_5_0 : nineSequentialPossible [0,5,6,7,8,3,1,2,4]=false := by decide +kernel
theorem nineJointFlag0_5_1 : nineJointPossible [0,5,6,7,8,1,3,4,2]=false := by decide +kernel
theorem nineAdjacentFlag0_5_1 : nineAdjacentPossible [0,5,6,7,8,1,3,4,2]=false := by decide +kernel
theorem nineSequentialFlag0_5_1 : nineSequentialPossible [0,5,6,7,8,1,3,4,2]=false := by decide +kernel
theorem nineJointFlag0_5_2 : nineJointPossible [0,5,7,6,8,3,1,2,4]=false := by decide +kernel
theorem nineAdjacentFlag0_5_2 : nineAdjacentPossible [0,5,7,6,8,3,1,2,4]=false := by decide +kernel
theorem nineSequentialFlag0_5_2 : nineSequentialPossible [0,5,7,6,8,3,1,2,4]=false := by decide +kernel
theorem nineJointFlag0_5_3 : nineJointPossible [0,5,7,6,8,1,3,4,2]=false := by decide +kernel
theorem nineAdjacentFlag0_5_3 : nineAdjacentPossible [0,5,7,6,8,1,3,4,2]=false := by decide +kernel
theorem nineSequentialFlag0_5_3 : nineSequentialPossible [0,5,7,6,8,1,3,4,2]=false := by decide +kernel
theorem nineJointFlag0_5_4 : nineJointPossible [0,5,7,8,6,3,1,2,4]=false := by decide +kernel
theorem nineAdjacentFlag0_5_4 : nineAdjacentPossible [0,5,7,8,6,3,1,2,4]=false := by decide +kernel
theorem nineSequentialFlag0_5_4 : nineSequentialPossible [0,5,7,8,6,3,1,2,4]=false := by decide +kernel
theorem nineJointFlag0_5_5 : nineJointPossible [0,5,7,8,6,1,3,4,2]=false := by decide +kernel
theorem nineAdjacentFlag0_5_5 : nineAdjacentPossible [0,5,7,8,6,1,3,4,2]=false := by decide +kernel
theorem nineSequentialFlag0_5_5 : nineSequentialPossible [0,5,7,8,6,1,3,4,2]=false := by decide +kernel
theorem nineJointFlag0_5_6 : nineJointPossible [0,5,6,8,7,3,1,2,4]=false := by decide +kernel
theorem nineAdjacentFlag0_5_6 : nineAdjacentPossible [0,5,6,8,7,3,1,2,4]=false := by decide +kernel
theorem nineSequentialFlag0_5_6 : nineSequentialPossible [0,5,6,8,7,3,1,2,4]=false := by decide +kernel
theorem nineJointFlag0_5_7 : nineJointPossible [0,5,6,8,7,1,3,4,2]=false := by decide +kernel
theorem nineAdjacentFlag0_5_7 : nineAdjacentPossible [0,5,6,8,7,1,3,4,2]=false := by decide +kernel
theorem nineSequentialFlag0_5_7 : nineSequentialPossible [0,5,6,8,7,1,3,4,2]=false := by decide +kernel
theorem nineJointFlag0_5_8 : nineJointPossible [0,5,8,6,7,3,1,2,4]=false := by decide +kernel
theorem nineAdjacentFlag0_5_8 : nineAdjacentPossible [0,5,8,6,7,3,1,2,4]=false := by decide +kernel
theorem nineSequentialFlag0_5_8 : nineSequentialPossible [0,5,8,6,7,3,1,2,4]=false := by decide +kernel
theorem nineJointFlag0_5_9 : nineJointPossible [0,5,8,6,7,1,3,4,2]=false := by decide +kernel
theorem nineAdjacentFlag0_5_9 : nineAdjacentPossible [0,5,8,6,7,1,3,4,2]=false := by decide +kernel
theorem nineSequentialFlag0_5_9 : nineSequentialPossible [0,5,8,6,7,1,3,4,2]=false := by decide +kernel
theorem nineJointFlag0_5_10 : nineJointPossible [0,5,8,7,6,3,1,2,4]=false := by decide +kernel
theorem nineAdjacentFlag0_5_10 : nineAdjacentPossible [0,5,8,7,6,3,1,2,4]=false := by decide +kernel
theorem nineSequentialFlag0_5_10 : nineSequentialPossible [0,5,8,7,6,3,1,2,4]=false := by decide +kernel
theorem nineJointFlag0_5_11 : nineJointPossible [0,5,8,7,6,1,3,4,2]=false := by decide +kernel
theorem nineAdjacentFlag0_5_11 : nineAdjacentPossible [0,5,8,7,6,1,3,4,2]=false := by decide +kernel
theorem nineSequentialFlag0_5_11 : nineSequentialPossible [0,5,8,7,6,1,3,4,2]=false := by decide +kernel

end ExactPath.TipGap.Finite
