import ExactPath.TipGapNineMoveFlags17

namespace ExactPath.TipGap.Finite
set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option Elab.async false


def nineJointPair1_7 : List (List (Fin 9)) := [[1,7,2,4,6,3,0,5,8],[1,7,4,2,6,3,0,5,8],[1,7,4,6,2,3,0,5,8],[1,7,2,6,4,3,0,5,8],[1,7,6,2,4,3,0,5,8],[1,7,6,4,2,3,0,5,8]]
theorem nineJointFilter1_7 : nineTables1_7.filter nineJointPossible=nineJointPair1_7 := by
  change ([[1,7,2,4,6,3,0,5,8],[1,7,4,2,6,3,0,5,8],[1,7,4,6,2,3,0,5,8],[1,7,2,6,4,3,0,5,8],[1,7,6,2,4,3,0,5,8],[1,7,6,4,2,3,0,5,8],[1,7,2,4,6,0,3,8,5],[1,7,4,2,6,0,3,8,5],[1,7,4,6,2,0,3,8,5],[1,7,2,6,4,0,3,8,5],[1,7,6,2,4,0,3,8,5],[1,7,6,4,2,0,3,8,5]] : List (List (Fin 9))).filter nineJointPossible = _
  simp only [List.filter_cons,List.filter_nil,nineJointFlag1_7_0, nineJointFlag1_7_1, nineJointFlag1_7_2, nineJointFlag1_7_3, nineJointFlag1_7_4, nineJointFlag1_7_5, nineJointFlag1_7_6, nineJointFlag1_7_7, nineJointFlag1_7_8, nineJointFlag1_7_9, nineJointFlag1_7_10, nineJointFlag1_7_11,Bool.false_eq_true,ite_true,ite_false]
  all_goals rfl

def nineAdjacentPair1_7 : List (List (Fin 9)) := []
theorem nineAdjacentFilter1_7 : nineTables1_7.filter nineAdjacentPossible=nineAdjacentPair1_7 := by
  change ([[1,7,2,4,6,3,0,5,8],[1,7,4,2,6,3,0,5,8],[1,7,4,6,2,3,0,5,8],[1,7,2,6,4,3,0,5,8],[1,7,6,2,4,3,0,5,8],[1,7,6,4,2,3,0,5,8],[1,7,2,4,6,0,3,8,5],[1,7,4,2,6,0,3,8,5],[1,7,4,6,2,0,3,8,5],[1,7,2,6,4,0,3,8,5],[1,7,6,2,4,0,3,8,5],[1,7,6,4,2,0,3,8,5]] : List (List (Fin 9))).filter nineAdjacentPossible = _
  simp only [List.filter_cons,List.filter_nil,nineAdjacentFlag1_7_0, nineAdjacentFlag1_7_1, nineAdjacentFlag1_7_2, nineAdjacentFlag1_7_3, nineAdjacentFlag1_7_4, nineAdjacentFlag1_7_5, nineAdjacentFlag1_7_6, nineAdjacentFlag1_7_7, nineAdjacentFlag1_7_8, nineAdjacentFlag1_7_9, nineAdjacentFlag1_7_10, nineAdjacentFlag1_7_11,Bool.false_eq_true,ite_true,ite_false]
  all_goals rfl

def nineSequentialPair1_7 : List (List (Fin 9)) := [[1,7,2,4,6,3,0,5,8],[1,7,4,2,6,3,0,5,8],[1,7,4,6,2,3,0,5,8],[1,7,2,6,4,3,0,5,8],[1,7,6,2,4,3,0,5,8],[1,7,6,4,2,3,0,5,8]]
theorem nineSequentialFilter1_7 : nineTables1_7.filter nineSequentialPossible=nineSequentialPair1_7 := by
  change ([[1,7,2,4,6,3,0,5,8],[1,7,4,2,6,3,0,5,8],[1,7,4,6,2,3,0,5,8],[1,7,2,6,4,3,0,5,8],[1,7,6,2,4,3,0,5,8],[1,7,6,4,2,3,0,5,8],[1,7,2,4,6,0,3,8,5],[1,7,4,2,6,0,3,8,5],[1,7,4,6,2,0,3,8,5],[1,7,2,6,4,0,3,8,5],[1,7,6,2,4,0,3,8,5],[1,7,6,4,2,0,3,8,5]] : List (List (Fin 9))).filter nineSequentialPossible = _
  simp only [List.filter_cons,List.filter_nil,nineSequentialFlag1_7_0, nineSequentialFlag1_7_1, nineSequentialFlag1_7_2, nineSequentialFlag1_7_3, nineSequentialFlag1_7_4, nineSequentialFlag1_7_5, nineSequentialFlag1_7_6, nineSequentialFlag1_7_7, nineSequentialFlag1_7_8, nineSequentialFlag1_7_9, nineSequentialFlag1_7_10, nineSequentialFlag1_7_11,Bool.false_eq_true,ite_true,ite_false]
  all_goals rfl

end ExactPath.TipGap.Finite
