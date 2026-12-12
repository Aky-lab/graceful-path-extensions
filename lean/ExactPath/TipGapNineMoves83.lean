import ExactPath.TipGapNineMoveFlags83

namespace ExactPath.TipGap.Finite
set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option Elab.async false


def nineJointPair8_3 : List (List (Fin 9)) := []
theorem nineJointFilter8_3 : nineTables8_3.filter nineJointPossible=nineJointPair8_3 := by
  change ([[8,3,0,1,2,5,7,6,4],[8,3,1,0,2,5,7,6,4],[8,3,1,2,0,5,7,6,4],[8,3,0,2,1,5,7,6,4],[8,3,2,0,1,5,7,6,4],[8,3,2,1,0,5,7,6,4],[8,3,0,1,2,7,5,4,6],[8,3,1,0,2,7,5,4,6],[8,3,1,2,0,7,5,4,6],[8,3,0,2,1,7,5,4,6],[8,3,2,0,1,7,5,4,6],[8,3,2,1,0,7,5,4,6]] : List (List (Fin 9))).filter nineJointPossible = _
  simp only [List.filter_cons,List.filter_nil,nineJointFlag8_3_0, nineJointFlag8_3_1, nineJointFlag8_3_2, nineJointFlag8_3_3, nineJointFlag8_3_4, nineJointFlag8_3_5, nineJointFlag8_3_6, nineJointFlag8_3_7, nineJointFlag8_3_8, nineJointFlag8_3_9, nineJointFlag8_3_10, nineJointFlag8_3_11,Bool.false_eq_true,ite_true,ite_false]
  all_goals rfl

def nineAdjacentPair8_3 : List (List (Fin 9)) := []
theorem nineAdjacentFilter8_3 : nineTables8_3.filter nineAdjacentPossible=nineAdjacentPair8_3 := by
  change ([[8,3,0,1,2,5,7,6,4],[8,3,1,0,2,5,7,6,4],[8,3,1,2,0,5,7,6,4],[8,3,0,2,1,5,7,6,4],[8,3,2,0,1,5,7,6,4],[8,3,2,1,0,5,7,6,4],[8,3,0,1,2,7,5,4,6],[8,3,1,0,2,7,5,4,6],[8,3,1,2,0,7,5,4,6],[8,3,0,2,1,7,5,4,6],[8,3,2,0,1,7,5,4,6],[8,3,2,1,0,7,5,4,6]] : List (List (Fin 9))).filter nineAdjacentPossible = _
  simp only [List.filter_cons,List.filter_nil,nineAdjacentFlag8_3_0, nineAdjacentFlag8_3_1, nineAdjacentFlag8_3_2, nineAdjacentFlag8_3_3, nineAdjacentFlag8_3_4, nineAdjacentFlag8_3_5, nineAdjacentFlag8_3_6, nineAdjacentFlag8_3_7, nineAdjacentFlag8_3_8, nineAdjacentFlag8_3_9, nineAdjacentFlag8_3_10, nineAdjacentFlag8_3_11,Bool.false_eq_true,ite_true,ite_false]
  all_goals rfl

def nineSequentialPair8_3 : List (List (Fin 9)) := []
theorem nineSequentialFilter8_3 : nineTables8_3.filter nineSequentialPossible=nineSequentialPair8_3 := by
  change ([[8,3,0,1,2,5,7,6,4],[8,3,1,0,2,5,7,6,4],[8,3,1,2,0,5,7,6,4],[8,3,0,2,1,5,7,6,4],[8,3,2,0,1,5,7,6,4],[8,3,2,1,0,5,7,6,4],[8,3,0,1,2,7,5,4,6],[8,3,1,0,2,7,5,4,6],[8,3,1,2,0,7,5,4,6],[8,3,0,2,1,7,5,4,6],[8,3,2,0,1,7,5,4,6],[8,3,2,1,0,7,5,4,6]] : List (List (Fin 9))).filter nineSequentialPossible = _
  simp only [List.filter_cons,List.filter_nil,nineSequentialFlag8_3_0, nineSequentialFlag8_3_1, nineSequentialFlag8_3_2, nineSequentialFlag8_3_3, nineSequentialFlag8_3_4, nineSequentialFlag8_3_5, nineSequentialFlag8_3_6, nineSequentialFlag8_3_7, nineSequentialFlag8_3_8, nineSequentialFlag8_3_9, nineSequentialFlag8_3_10, nineSequentialFlag8_3_11,Bool.false_eq_true,ite_true,ite_false]
  all_goals rfl

end ExactPath.TipGap.Finite
