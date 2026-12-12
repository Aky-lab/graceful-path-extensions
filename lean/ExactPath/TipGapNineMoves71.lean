import ExactPath.TipGapNineMoveFlags71

namespace ExactPath.TipGap.Finite
set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option Elab.async false


def nineJointPair7_1 : List (List (Fin 9)) := [[7,1,2,4,6,5,8,3,0],[7,1,4,2,6,5,8,3,0],[7,1,4,6,2,5,8,3,0],[7,1,2,6,4,5,8,3,0],[7,1,6,2,4,5,8,3,0],[7,1,6,4,2,5,8,3,0]]
theorem nineJointFilter7_1 : nineTables7_1.filter nineJointPossible=nineJointPair7_1 := by
  change ([[7,1,2,4,6,5,8,3,0],[7,1,4,2,6,5,8,3,0],[7,1,4,6,2,5,8,3,0],[7,1,2,6,4,5,8,3,0],[7,1,6,2,4,5,8,3,0],[7,1,6,4,2,5,8,3,0],[7,1,2,4,6,8,5,0,3],[7,1,4,2,6,8,5,0,3],[7,1,4,6,2,8,5,0,3],[7,1,2,6,4,8,5,0,3],[7,1,6,2,4,8,5,0,3],[7,1,6,4,2,8,5,0,3]] : List (List (Fin 9))).filter nineJointPossible = _
  simp only [List.filter_cons,List.filter_nil,nineJointFlag7_1_0, nineJointFlag7_1_1, nineJointFlag7_1_2, nineJointFlag7_1_3, nineJointFlag7_1_4, nineJointFlag7_1_5, nineJointFlag7_1_6, nineJointFlag7_1_7, nineJointFlag7_1_8, nineJointFlag7_1_9, nineJointFlag7_1_10, nineJointFlag7_1_11,Bool.false_eq_true,ite_true,ite_false]
  all_goals rfl

def nineAdjacentPair7_1 : List (List (Fin 9)) := []
theorem nineAdjacentFilter7_1 : nineTables7_1.filter nineAdjacentPossible=nineAdjacentPair7_1 := by
  change ([[7,1,2,4,6,5,8,3,0],[7,1,4,2,6,5,8,3,0],[7,1,4,6,2,5,8,3,0],[7,1,2,6,4,5,8,3,0],[7,1,6,2,4,5,8,3,0],[7,1,6,4,2,5,8,3,0],[7,1,2,4,6,8,5,0,3],[7,1,4,2,6,8,5,0,3],[7,1,4,6,2,8,5,0,3],[7,1,2,6,4,8,5,0,3],[7,1,6,2,4,8,5,0,3],[7,1,6,4,2,8,5,0,3]] : List (List (Fin 9))).filter nineAdjacentPossible = _
  simp only [List.filter_cons,List.filter_nil,nineAdjacentFlag7_1_0, nineAdjacentFlag7_1_1, nineAdjacentFlag7_1_2, nineAdjacentFlag7_1_3, nineAdjacentFlag7_1_4, nineAdjacentFlag7_1_5, nineAdjacentFlag7_1_6, nineAdjacentFlag7_1_7, nineAdjacentFlag7_1_8, nineAdjacentFlag7_1_9, nineAdjacentFlag7_1_10, nineAdjacentFlag7_1_11,Bool.false_eq_true,ite_true,ite_false]
  all_goals rfl

def nineSequentialPair7_1 : List (List (Fin 9)) := [[7,1,2,4,6,5,8,3,0],[7,1,4,2,6,5,8,3,0],[7,1,4,6,2,5,8,3,0],[7,1,2,6,4,5,8,3,0],[7,1,6,2,4,5,8,3,0],[7,1,6,4,2,5,8,3,0]]
theorem nineSequentialFilter7_1 : nineTables7_1.filter nineSequentialPossible=nineSequentialPair7_1 := by
  change ([[7,1,2,4,6,5,8,3,0],[7,1,4,2,6,5,8,3,0],[7,1,4,6,2,5,8,3,0],[7,1,2,6,4,5,8,3,0],[7,1,6,2,4,5,8,3,0],[7,1,6,4,2,5,8,3,0],[7,1,2,4,6,8,5,0,3],[7,1,4,2,6,8,5,0,3],[7,1,4,6,2,8,5,0,3],[7,1,2,6,4,8,5,0,3],[7,1,6,2,4,8,5,0,3],[7,1,6,4,2,8,5,0,3]] : List (List (Fin 9))).filter nineSequentialPossible = _
  simp only [List.filter_cons,List.filter_nil,nineSequentialFlag7_1_0, nineSequentialFlag7_1_1, nineSequentialFlag7_1_2, nineSequentialFlag7_1_3, nineSequentialFlag7_1_4, nineSequentialFlag7_1_5, nineSequentialFlag7_1_6, nineSequentialFlag7_1_7, nineSequentialFlag7_1_8, nineSequentialFlag7_1_9, nineSequentialFlag7_1_10, nineSequentialFlag7_1_11,Bool.false_eq_true,ite_true,ite_false]
  all_goals rfl

end ExactPath.TipGap.Finite
