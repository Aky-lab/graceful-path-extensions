import ExactPath.TipGapNineMoveFlags38

namespace ExactPath.TipGap.Finite
set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option Elab.async false


def nineJointPair3_8 : List (List (Fin 9)) := []
theorem nineJointFilter3_8 : nineTables3_8.filter nineJointPossible=nineJointPair3_8 := by
  change ([[3,8,2,5,6,0,1,4,7],[3,8,5,2,6,0,1,4,7],[3,8,5,6,2,0,1,4,7],[3,8,2,5,6,1,0,7,4],[3,8,5,2,6,1,0,7,4],[3,8,5,6,2,1,0,7,4],[3,8,2,6,5,0,1,4,7],[3,8,6,2,5,0,1,4,7],[3,8,6,5,2,0,1,4,7],[3,8,2,6,5,1,0,7,4],[3,8,6,2,5,1,0,7,4],[3,8,6,5,2,1,0,7,4],[3,8,2,5,7,1,0,4,6],[3,8,5,2,7,1,0,4,6],[3,8,5,7,2,1,0,4,6],[3,8,2,5,7,0,1,6,4],[3,8,5,2,7,0,1,6,4],[3,8,5,7,2,0,1,6,4],[3,8,2,7,5,1,0,4,6],[3,8,7,2,5,1,0,4,6],[3,8,7,5,2,1,0,4,6],[3,8,2,7,5,0,1,6,4],[3,8,7,2,5,0,1,6,4],[3,8,7,5,2,0,1,6,4]] : List (List (Fin 9))).filter nineJointPossible = _
  simp only [List.filter_cons,List.filter_nil,nineJointFlag3_8_0, nineJointFlag3_8_1, nineJointFlag3_8_2, nineJointFlag3_8_3, nineJointFlag3_8_4, nineJointFlag3_8_5, nineJointFlag3_8_6, nineJointFlag3_8_7, nineJointFlag3_8_8, nineJointFlag3_8_9, nineJointFlag3_8_10, nineJointFlag3_8_11, nineJointFlag3_8_12, nineJointFlag3_8_13, nineJointFlag3_8_14, nineJointFlag3_8_15, nineJointFlag3_8_16, nineJointFlag3_8_17, nineJointFlag3_8_18, nineJointFlag3_8_19, nineJointFlag3_8_20, nineJointFlag3_8_21, nineJointFlag3_8_22, nineJointFlag3_8_23,Bool.false_eq_true,ite_true,ite_false]
  all_goals rfl

def nineAdjacentPair3_8 : List (List (Fin 9)) := []
theorem nineAdjacentFilter3_8 : nineTables3_8.filter nineAdjacentPossible=nineAdjacentPair3_8 := by
  change ([[3,8,2,5,6,0,1,4,7],[3,8,5,2,6,0,1,4,7],[3,8,5,6,2,0,1,4,7],[3,8,2,5,6,1,0,7,4],[3,8,5,2,6,1,0,7,4],[3,8,5,6,2,1,0,7,4],[3,8,2,6,5,0,1,4,7],[3,8,6,2,5,0,1,4,7],[3,8,6,5,2,0,1,4,7],[3,8,2,6,5,1,0,7,4],[3,8,6,2,5,1,0,7,4],[3,8,6,5,2,1,0,7,4],[3,8,2,5,7,1,0,4,6],[3,8,5,2,7,1,0,4,6],[3,8,5,7,2,1,0,4,6],[3,8,2,5,7,0,1,6,4],[3,8,5,2,7,0,1,6,4],[3,8,5,7,2,0,1,6,4],[3,8,2,7,5,1,0,4,6],[3,8,7,2,5,1,0,4,6],[3,8,7,5,2,1,0,4,6],[3,8,2,7,5,0,1,6,4],[3,8,7,2,5,0,1,6,4],[3,8,7,5,2,0,1,6,4]] : List (List (Fin 9))).filter nineAdjacentPossible = _
  simp only [List.filter_cons,List.filter_nil,nineAdjacentFlag3_8_0, nineAdjacentFlag3_8_1, nineAdjacentFlag3_8_2, nineAdjacentFlag3_8_3, nineAdjacentFlag3_8_4, nineAdjacentFlag3_8_5, nineAdjacentFlag3_8_6, nineAdjacentFlag3_8_7, nineAdjacentFlag3_8_8, nineAdjacentFlag3_8_9, nineAdjacentFlag3_8_10, nineAdjacentFlag3_8_11, nineAdjacentFlag3_8_12, nineAdjacentFlag3_8_13, nineAdjacentFlag3_8_14, nineAdjacentFlag3_8_15, nineAdjacentFlag3_8_16, nineAdjacentFlag3_8_17, nineAdjacentFlag3_8_18, nineAdjacentFlag3_8_19, nineAdjacentFlag3_8_20, nineAdjacentFlag3_8_21, nineAdjacentFlag3_8_22, nineAdjacentFlag3_8_23,Bool.false_eq_true,ite_true,ite_false]
  all_goals rfl

def nineSequentialPair3_8 : List (List (Fin 9)) := []
theorem nineSequentialFilter3_8 : nineTables3_8.filter nineSequentialPossible=nineSequentialPair3_8 := by
  change ([[3,8,2,5,6,0,1,4,7],[3,8,5,2,6,0,1,4,7],[3,8,5,6,2,0,1,4,7],[3,8,2,5,6,1,0,7,4],[3,8,5,2,6,1,0,7,4],[3,8,5,6,2,1,0,7,4],[3,8,2,6,5,0,1,4,7],[3,8,6,2,5,0,1,4,7],[3,8,6,5,2,0,1,4,7],[3,8,2,6,5,1,0,7,4],[3,8,6,2,5,1,0,7,4],[3,8,6,5,2,1,0,7,4],[3,8,2,5,7,1,0,4,6],[3,8,5,2,7,1,0,4,6],[3,8,5,7,2,1,0,4,6],[3,8,2,5,7,0,1,6,4],[3,8,5,2,7,0,1,6,4],[3,8,5,7,2,0,1,6,4],[3,8,2,7,5,1,0,4,6],[3,8,7,2,5,1,0,4,6],[3,8,7,5,2,1,0,4,6],[3,8,2,7,5,0,1,6,4],[3,8,7,2,5,0,1,6,4],[3,8,7,5,2,0,1,6,4]] : List (List (Fin 9))).filter nineSequentialPossible = _
  simp only [List.filter_cons,List.filter_nil,nineSequentialFlag3_8_0, nineSequentialFlag3_8_1, nineSequentialFlag3_8_2, nineSequentialFlag3_8_3, nineSequentialFlag3_8_4, nineSequentialFlag3_8_5, nineSequentialFlag3_8_6, nineSequentialFlag3_8_7, nineSequentialFlag3_8_8, nineSequentialFlag3_8_9, nineSequentialFlag3_8_10, nineSequentialFlag3_8_11, nineSequentialFlag3_8_12, nineSequentialFlag3_8_13, nineSequentialFlag3_8_14, nineSequentialFlag3_8_15, nineSequentialFlag3_8_16, nineSequentialFlag3_8_17, nineSequentialFlag3_8_18, nineSequentialFlag3_8_19, nineSequentialFlag3_8_20, nineSequentialFlag3_8_21, nineSequentialFlag3_8_22, nineSequentialFlag3_8_23,Bool.false_eq_true,ite_true,ite_false]
  all_goals rfl

end ExactPath.TipGap.Finite
