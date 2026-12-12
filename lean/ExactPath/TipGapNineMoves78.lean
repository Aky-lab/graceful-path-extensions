import ExactPath.TipGapNineMoveFlags78

namespace ExactPath.TipGap.Finite
set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option Elab.async false


def nineJointPair7_8 : List (List (Fin 9)) := []
theorem nineJointFilter7_8 : nineTables7_8.filter nineJointPossible=nineJointPair7_8 := by
  change ([[7,8,2,3,5,1,0,4,6],[7,8,3,2,5,1,0,4,6],[7,8,3,5,2,1,0,4,6],[7,8,2,5,3,1,0,4,6],[7,8,5,2,3,1,0,4,6],[7,8,5,3,2,1,0,4,6],[7,8,2,3,5,0,1,6,4],[7,8,3,2,5,0,1,6,4],[7,8,3,5,2,0,1,6,4],[7,8,2,5,3,0,1,6,4],[7,8,5,2,3,0,1,6,4],[7,8,5,3,2,0,1,6,4]] : List (List (Fin 9))).filter nineJointPossible = _
  simp only [List.filter_cons,List.filter_nil,nineJointFlag7_8_0, nineJointFlag7_8_1, nineJointFlag7_8_2, nineJointFlag7_8_3, nineJointFlag7_8_4, nineJointFlag7_8_5, nineJointFlag7_8_6, nineJointFlag7_8_7, nineJointFlag7_8_8, nineJointFlag7_8_9, nineJointFlag7_8_10, nineJointFlag7_8_11,Bool.false_eq_true,ite_true,ite_false]
  all_goals rfl

def nineAdjacentPair7_8 : List (List (Fin 9)) := []
theorem nineAdjacentFilter7_8 : nineTables7_8.filter nineAdjacentPossible=nineAdjacentPair7_8 := by
  change ([[7,8,2,3,5,1,0,4,6],[7,8,3,2,5,1,0,4,6],[7,8,3,5,2,1,0,4,6],[7,8,2,5,3,1,0,4,6],[7,8,5,2,3,1,0,4,6],[7,8,5,3,2,1,0,4,6],[7,8,2,3,5,0,1,6,4],[7,8,3,2,5,0,1,6,4],[7,8,3,5,2,0,1,6,4],[7,8,2,5,3,0,1,6,4],[7,8,5,2,3,0,1,6,4],[7,8,5,3,2,0,1,6,4]] : List (List (Fin 9))).filter nineAdjacentPossible = _
  simp only [List.filter_cons,List.filter_nil,nineAdjacentFlag7_8_0, nineAdjacentFlag7_8_1, nineAdjacentFlag7_8_2, nineAdjacentFlag7_8_3, nineAdjacentFlag7_8_4, nineAdjacentFlag7_8_5, nineAdjacentFlag7_8_6, nineAdjacentFlag7_8_7, nineAdjacentFlag7_8_8, nineAdjacentFlag7_8_9, nineAdjacentFlag7_8_10, nineAdjacentFlag7_8_11,Bool.false_eq_true,ite_true,ite_false]
  all_goals rfl

def nineSequentialPair7_8 : List (List (Fin 9)) := []
theorem nineSequentialFilter7_8 : nineTables7_8.filter nineSequentialPossible=nineSequentialPair7_8 := by
  change ([[7,8,2,3,5,1,0,4,6],[7,8,3,2,5,1,0,4,6],[7,8,3,5,2,1,0,4,6],[7,8,2,5,3,1,0,4,6],[7,8,5,2,3,1,0,4,6],[7,8,5,3,2,1,0,4,6],[7,8,2,3,5,0,1,6,4],[7,8,3,2,5,0,1,6,4],[7,8,3,5,2,0,1,6,4],[7,8,2,5,3,0,1,6,4],[7,8,5,2,3,0,1,6,4],[7,8,5,3,2,0,1,6,4]] : List (List (Fin 9))).filter nineSequentialPossible = _
  simp only [List.filter_cons,List.filter_nil,nineSequentialFlag7_8_0, nineSequentialFlag7_8_1, nineSequentialFlag7_8_2, nineSequentialFlag7_8_3, nineSequentialFlag7_8_4, nineSequentialFlag7_8_5, nineSequentialFlag7_8_6, nineSequentialFlag7_8_7, nineSequentialFlag7_8_8, nineSequentialFlag7_8_9, nineSequentialFlag7_8_10, nineSequentialFlag7_8_11,Bool.false_eq_true,ite_true,ite_false]
  all_goals rfl

end ExactPath.TipGap.Finite
