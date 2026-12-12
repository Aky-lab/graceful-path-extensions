import ExactPath.TipGapNineMoveFlags05

namespace ExactPath.TipGap.Finite
set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option Elab.async false


def nineJointPair0_5 : List (List (Fin 9)) := []
theorem nineJointFilter0_5 : nineTables0_5.filter nineJointPossible=nineJointPair0_5 := by
  change ([[0,5,6,7,8,3,1,2,4],[0,5,6,7,8,1,3,4,2],[0,5,7,6,8,3,1,2,4],[0,5,7,6,8,1,3,4,2],[0,5,7,8,6,3,1,2,4],[0,5,7,8,6,1,3,4,2],[0,5,6,8,7,3,1,2,4],[0,5,6,8,7,1,3,4,2],[0,5,8,6,7,3,1,2,4],[0,5,8,6,7,1,3,4,2],[0,5,8,7,6,3,1,2,4],[0,5,8,7,6,1,3,4,2]] : List (List (Fin 9))).filter nineJointPossible = _
  simp only [List.filter_cons,List.filter_nil,nineJointFlag0_5_0, nineJointFlag0_5_1, nineJointFlag0_5_2, nineJointFlag0_5_3, nineJointFlag0_5_4, nineJointFlag0_5_5, nineJointFlag0_5_6, nineJointFlag0_5_7, nineJointFlag0_5_8, nineJointFlag0_5_9, nineJointFlag0_5_10, nineJointFlag0_5_11,Bool.false_eq_true,ite_true,ite_false]
  all_goals rfl

def nineAdjacentPair0_5 : List (List (Fin 9)) := []
theorem nineAdjacentFilter0_5 : nineTables0_5.filter nineAdjacentPossible=nineAdjacentPair0_5 := by
  change ([[0,5,6,7,8,3,1,2,4],[0,5,6,7,8,1,3,4,2],[0,5,7,6,8,3,1,2,4],[0,5,7,6,8,1,3,4,2],[0,5,7,8,6,3,1,2,4],[0,5,7,8,6,1,3,4,2],[0,5,6,8,7,3,1,2,4],[0,5,6,8,7,1,3,4,2],[0,5,8,6,7,3,1,2,4],[0,5,8,6,7,1,3,4,2],[0,5,8,7,6,3,1,2,4],[0,5,8,7,6,1,3,4,2]] : List (List (Fin 9))).filter nineAdjacentPossible = _
  simp only [List.filter_cons,List.filter_nil,nineAdjacentFlag0_5_0, nineAdjacentFlag0_5_1, nineAdjacentFlag0_5_2, nineAdjacentFlag0_5_3, nineAdjacentFlag0_5_4, nineAdjacentFlag0_5_5, nineAdjacentFlag0_5_6, nineAdjacentFlag0_5_7, nineAdjacentFlag0_5_8, nineAdjacentFlag0_5_9, nineAdjacentFlag0_5_10, nineAdjacentFlag0_5_11,Bool.false_eq_true,ite_true,ite_false]
  all_goals rfl

def nineSequentialPair0_5 : List (List (Fin 9)) := []
theorem nineSequentialFilter0_5 : nineTables0_5.filter nineSequentialPossible=nineSequentialPair0_5 := by
  change ([[0,5,6,7,8,3,1,2,4],[0,5,6,7,8,1,3,4,2],[0,5,7,6,8,3,1,2,4],[0,5,7,6,8,1,3,4,2],[0,5,7,8,6,3,1,2,4],[0,5,7,8,6,1,3,4,2],[0,5,6,8,7,3,1,2,4],[0,5,6,8,7,1,3,4,2],[0,5,8,6,7,3,1,2,4],[0,5,8,6,7,1,3,4,2],[0,5,8,7,6,3,1,2,4],[0,5,8,7,6,1,3,4,2]] : List (List (Fin 9))).filter nineSequentialPossible = _
  simp only [List.filter_cons,List.filter_nil,nineSequentialFlag0_5_0, nineSequentialFlag0_5_1, nineSequentialFlag0_5_2, nineSequentialFlag0_5_3, nineSequentialFlag0_5_4, nineSequentialFlag0_5_5, nineSequentialFlag0_5_6, nineSequentialFlag0_5_7, nineSequentialFlag0_5_8, nineSequentialFlag0_5_9, nineSequentialFlag0_5_10, nineSequentialFlag0_5_11,Bool.false_eq_true,ite_true,ite_false]
  all_goals rfl

end ExactPath.TipGap.Finite
