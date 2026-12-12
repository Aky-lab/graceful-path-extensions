import ExactPath.TipGapNineMoveFlags18

namespace ExactPath.TipGap.Finite
set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option Elab.async false


def nineJointPair1_8 : List (List (Fin 9)) := []
theorem nineJointFilter1_8 : nineTables1_8.filter nineJointPossible=nineJointPair1_8 := by
  change ([[1,8,2,6,7,5,0,3,4],[1,8,6,2,7,5,0,3,4],[1,8,6,7,2,5,0,3,4],[1,8,2,6,7,0,5,4,3],[1,8,6,2,7,0,5,4,3],[1,8,6,7,2,0,5,4,3],[1,8,3,4,5,7,0,2,6],[1,8,3,4,5,0,7,6,2],[1,8,4,3,5,7,0,2,6],[1,8,4,3,5,0,7,6,2],[1,8,4,5,3,7,0,2,6],[1,8,4,5,3,0,7,6,2],[1,8,3,5,4,7,0,2,6],[1,8,3,5,4,0,7,6,2],[1,8,5,3,4,7,0,2,6],[1,8,5,3,4,0,7,6,2],[1,8,5,4,3,7,0,2,6],[1,8,5,4,3,0,7,6,2],[1,8,2,7,6,5,0,3,4],[1,8,7,2,6,5,0,3,4],[1,8,7,6,2,5,0,3,4],[1,8,2,7,6,0,5,4,3],[1,8,7,2,6,0,5,4,3],[1,8,7,6,2,0,5,4,3]] : List (List (Fin 9))).filter nineJointPossible = _
  simp only [List.filter_cons,List.filter_nil,nineJointFlag1_8_0, nineJointFlag1_8_1, nineJointFlag1_8_2, nineJointFlag1_8_3, nineJointFlag1_8_4, nineJointFlag1_8_5, nineJointFlag1_8_6, nineJointFlag1_8_7, nineJointFlag1_8_8, nineJointFlag1_8_9, nineJointFlag1_8_10, nineJointFlag1_8_11, nineJointFlag1_8_12, nineJointFlag1_8_13, nineJointFlag1_8_14, nineJointFlag1_8_15, nineJointFlag1_8_16, nineJointFlag1_8_17, nineJointFlag1_8_18, nineJointFlag1_8_19, nineJointFlag1_8_20, nineJointFlag1_8_21, nineJointFlag1_8_22, nineJointFlag1_8_23,Bool.false_eq_true,ite_true,ite_false]
  all_goals rfl

def nineAdjacentPair1_8 : List (List (Fin 9)) := []
theorem nineAdjacentFilter1_8 : nineTables1_8.filter nineAdjacentPossible=nineAdjacentPair1_8 := by
  change ([[1,8,2,6,7,5,0,3,4],[1,8,6,2,7,5,0,3,4],[1,8,6,7,2,5,0,3,4],[1,8,2,6,7,0,5,4,3],[1,8,6,2,7,0,5,4,3],[1,8,6,7,2,0,5,4,3],[1,8,3,4,5,7,0,2,6],[1,8,3,4,5,0,7,6,2],[1,8,4,3,5,7,0,2,6],[1,8,4,3,5,0,7,6,2],[1,8,4,5,3,7,0,2,6],[1,8,4,5,3,0,7,6,2],[1,8,3,5,4,7,0,2,6],[1,8,3,5,4,0,7,6,2],[1,8,5,3,4,7,0,2,6],[1,8,5,3,4,0,7,6,2],[1,8,5,4,3,7,0,2,6],[1,8,5,4,3,0,7,6,2],[1,8,2,7,6,5,0,3,4],[1,8,7,2,6,5,0,3,4],[1,8,7,6,2,5,0,3,4],[1,8,2,7,6,0,5,4,3],[1,8,7,2,6,0,5,4,3],[1,8,7,6,2,0,5,4,3]] : List (List (Fin 9))).filter nineAdjacentPossible = _
  simp only [List.filter_cons,List.filter_nil,nineAdjacentFlag1_8_0, nineAdjacentFlag1_8_1, nineAdjacentFlag1_8_2, nineAdjacentFlag1_8_3, nineAdjacentFlag1_8_4, nineAdjacentFlag1_8_5, nineAdjacentFlag1_8_6, nineAdjacentFlag1_8_7, nineAdjacentFlag1_8_8, nineAdjacentFlag1_8_9, nineAdjacentFlag1_8_10, nineAdjacentFlag1_8_11, nineAdjacentFlag1_8_12, nineAdjacentFlag1_8_13, nineAdjacentFlag1_8_14, nineAdjacentFlag1_8_15, nineAdjacentFlag1_8_16, nineAdjacentFlag1_8_17, nineAdjacentFlag1_8_18, nineAdjacentFlag1_8_19, nineAdjacentFlag1_8_20, nineAdjacentFlag1_8_21, nineAdjacentFlag1_8_22, nineAdjacentFlag1_8_23,Bool.false_eq_true,ite_true,ite_false]
  all_goals rfl

def nineSequentialPair1_8 : List (List (Fin 9)) := []
theorem nineSequentialFilter1_8 : nineTables1_8.filter nineSequentialPossible=nineSequentialPair1_8 := by
  change ([[1,8,2,6,7,5,0,3,4],[1,8,6,2,7,5,0,3,4],[1,8,6,7,2,5,0,3,4],[1,8,2,6,7,0,5,4,3],[1,8,6,2,7,0,5,4,3],[1,8,6,7,2,0,5,4,3],[1,8,3,4,5,7,0,2,6],[1,8,3,4,5,0,7,6,2],[1,8,4,3,5,7,0,2,6],[1,8,4,3,5,0,7,6,2],[1,8,4,5,3,7,0,2,6],[1,8,4,5,3,0,7,6,2],[1,8,3,5,4,7,0,2,6],[1,8,3,5,4,0,7,6,2],[1,8,5,3,4,7,0,2,6],[1,8,5,3,4,0,7,6,2],[1,8,5,4,3,7,0,2,6],[1,8,5,4,3,0,7,6,2],[1,8,2,7,6,5,0,3,4],[1,8,7,2,6,5,0,3,4],[1,8,7,6,2,5,0,3,4],[1,8,2,7,6,0,5,4,3],[1,8,7,2,6,0,5,4,3],[1,8,7,6,2,0,5,4,3]] : List (List (Fin 9))).filter nineSequentialPossible = _
  simp only [List.filter_cons,List.filter_nil,nineSequentialFlag1_8_0, nineSequentialFlag1_8_1, nineSequentialFlag1_8_2, nineSequentialFlag1_8_3, nineSequentialFlag1_8_4, nineSequentialFlag1_8_5, nineSequentialFlag1_8_6, nineSequentialFlag1_8_7, nineSequentialFlag1_8_8, nineSequentialFlag1_8_9, nineSequentialFlag1_8_10, nineSequentialFlag1_8_11, nineSequentialFlag1_8_12, nineSequentialFlag1_8_13, nineSequentialFlag1_8_14, nineSequentialFlag1_8_15, nineSequentialFlag1_8_16, nineSequentialFlag1_8_17, nineSequentialFlag1_8_18, nineSequentialFlag1_8_19, nineSequentialFlag1_8_20, nineSequentialFlag1_8_21, nineSequentialFlag1_8_22, nineSequentialFlag1_8_23,Bool.false_eq_true,ite_true,ite_false]
  all_goals rfl

end ExactPath.TipGap.Finite
