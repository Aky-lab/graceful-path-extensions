import ExactPath.TipGapNineMoveFlags10

namespace ExactPath.TipGap.Finite
set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option Elab.async false


def nineJointPair1_0 : List (List (Fin 9)) := []
theorem nineJointFilter1_0 : nineTables1_0.filter nineJointPossible=nineJointPair1_0 := by
  change ([[1,0,3,5,6,7,8,4,2],[1,0,5,3,6,7,8,4,2],[1,0,5,6,3,7,8,4,2],[1,0,3,6,5,7,8,4,2],[1,0,6,3,5,7,8,4,2],[1,0,6,5,3,7,8,4,2],[1,0,3,5,6,8,7,2,4],[1,0,5,3,6,8,7,2,4],[1,0,5,6,3,8,7,2,4],[1,0,3,6,5,8,7,2,4],[1,0,6,3,5,8,7,2,4],[1,0,6,5,3,8,7,2,4]] : List (List (Fin 9))).filter nineJointPossible = _
  simp only [List.filter_cons,List.filter_nil,nineJointFlag1_0_0, nineJointFlag1_0_1, nineJointFlag1_0_2, nineJointFlag1_0_3, nineJointFlag1_0_4, nineJointFlag1_0_5, nineJointFlag1_0_6, nineJointFlag1_0_7, nineJointFlag1_0_8, nineJointFlag1_0_9, nineJointFlag1_0_10, nineJointFlag1_0_11,Bool.false_eq_true,ite_true,ite_false]
  all_goals rfl

def nineAdjacentPair1_0 : List (List (Fin 9)) := []
theorem nineAdjacentFilter1_0 : nineTables1_0.filter nineAdjacentPossible=nineAdjacentPair1_0 := by
  change ([[1,0,3,5,6,7,8,4,2],[1,0,5,3,6,7,8,4,2],[1,0,5,6,3,7,8,4,2],[1,0,3,6,5,7,8,4,2],[1,0,6,3,5,7,8,4,2],[1,0,6,5,3,7,8,4,2],[1,0,3,5,6,8,7,2,4],[1,0,5,3,6,8,7,2,4],[1,0,5,6,3,8,7,2,4],[1,0,3,6,5,8,7,2,4],[1,0,6,3,5,8,7,2,4],[1,0,6,5,3,8,7,2,4]] : List (List (Fin 9))).filter nineAdjacentPossible = _
  simp only [List.filter_cons,List.filter_nil,nineAdjacentFlag1_0_0, nineAdjacentFlag1_0_1, nineAdjacentFlag1_0_2, nineAdjacentFlag1_0_3, nineAdjacentFlag1_0_4, nineAdjacentFlag1_0_5, nineAdjacentFlag1_0_6, nineAdjacentFlag1_0_7, nineAdjacentFlag1_0_8, nineAdjacentFlag1_0_9, nineAdjacentFlag1_0_10, nineAdjacentFlag1_0_11,Bool.false_eq_true,ite_true,ite_false]
  all_goals rfl

def nineSequentialPair1_0 : List (List (Fin 9)) := []
theorem nineSequentialFilter1_0 : nineTables1_0.filter nineSequentialPossible=nineSequentialPair1_0 := by
  change ([[1,0,3,5,6,7,8,4,2],[1,0,5,3,6,7,8,4,2],[1,0,5,6,3,7,8,4,2],[1,0,3,6,5,7,8,4,2],[1,0,6,3,5,7,8,4,2],[1,0,6,5,3,7,8,4,2],[1,0,3,5,6,8,7,2,4],[1,0,5,3,6,8,7,2,4],[1,0,5,6,3,8,7,2,4],[1,0,3,6,5,8,7,2,4],[1,0,6,3,5,8,7,2,4],[1,0,6,5,3,8,7,2,4]] : List (List (Fin 9))).filter nineSequentialPossible = _
  simp only [List.filter_cons,List.filter_nil,nineSequentialFlag1_0_0, nineSequentialFlag1_0_1, nineSequentialFlag1_0_2, nineSequentialFlag1_0_3, nineSequentialFlag1_0_4, nineSequentialFlag1_0_5, nineSequentialFlag1_0_6, nineSequentialFlag1_0_7, nineSequentialFlag1_0_8, nineSequentialFlag1_0_9, nineSequentialFlag1_0_10, nineSequentialFlag1_0_11,Bool.false_eq_true,ite_true,ite_false]
  all_goals rfl

end ExactPath.TipGap.Finite
