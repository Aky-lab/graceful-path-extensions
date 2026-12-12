import ExactPath.TipGapNineMoveFlags70

namespace ExactPath.TipGap.Finite
set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option Elab.async false


def nineJointPair7_0 : List (List (Fin 9)) := []
theorem nineJointFilter7_0 : nineTables7_0.filter nineJointPossible=nineJointPair7_0 := by
  change ([[7,0,1,2,6,8,3,4,5],[7,0,2,1,6,8,3,4,5],[7,0,2,6,1,8,3,4,5],[7,0,1,6,2,8,3,4,5],[7,0,6,1,2,8,3,4,5],[7,0,6,2,1,8,3,4,5],[7,0,1,2,6,3,8,5,4],[7,0,2,1,6,3,8,5,4],[7,0,2,6,1,3,8,5,4],[7,0,1,6,2,3,8,5,4],[7,0,6,1,2,3,8,5,4],[7,0,6,2,1,3,8,5,4],[7,0,3,4,5,8,1,2,6],[7,0,3,4,5,1,8,6,2],[7,0,4,3,5,8,1,2,6],[7,0,4,3,5,1,8,6,2],[7,0,4,5,3,8,1,2,6],[7,0,4,5,3,1,8,6,2],[7,0,3,5,4,8,1,2,6],[7,0,3,5,4,1,8,6,2],[7,0,5,3,4,8,1,2,6],[7,0,5,3,4,1,8,6,2],[7,0,5,4,3,8,1,2,6],[7,0,5,4,3,1,8,6,2]] : List (List (Fin 9))).filter nineJointPossible = _
  simp only [List.filter_cons,List.filter_nil,nineJointFlag7_0_0, nineJointFlag7_0_1, nineJointFlag7_0_2, nineJointFlag7_0_3, nineJointFlag7_0_4, nineJointFlag7_0_5, nineJointFlag7_0_6, nineJointFlag7_0_7, nineJointFlag7_0_8, nineJointFlag7_0_9, nineJointFlag7_0_10, nineJointFlag7_0_11, nineJointFlag7_0_12, nineJointFlag7_0_13, nineJointFlag7_0_14, nineJointFlag7_0_15, nineJointFlag7_0_16, nineJointFlag7_0_17, nineJointFlag7_0_18, nineJointFlag7_0_19, nineJointFlag7_0_20, nineJointFlag7_0_21, nineJointFlag7_0_22, nineJointFlag7_0_23,Bool.false_eq_true,ite_true,ite_false]
  all_goals rfl

def nineAdjacentPair7_0 : List (List (Fin 9)) := []
theorem nineAdjacentFilter7_0 : nineTables7_0.filter nineAdjacentPossible=nineAdjacentPair7_0 := by
  change ([[7,0,1,2,6,8,3,4,5],[7,0,2,1,6,8,3,4,5],[7,0,2,6,1,8,3,4,5],[7,0,1,6,2,8,3,4,5],[7,0,6,1,2,8,3,4,5],[7,0,6,2,1,8,3,4,5],[7,0,1,2,6,3,8,5,4],[7,0,2,1,6,3,8,5,4],[7,0,2,6,1,3,8,5,4],[7,0,1,6,2,3,8,5,4],[7,0,6,1,2,3,8,5,4],[7,0,6,2,1,3,8,5,4],[7,0,3,4,5,8,1,2,6],[7,0,3,4,5,1,8,6,2],[7,0,4,3,5,8,1,2,6],[7,0,4,3,5,1,8,6,2],[7,0,4,5,3,8,1,2,6],[7,0,4,5,3,1,8,6,2],[7,0,3,5,4,8,1,2,6],[7,0,3,5,4,1,8,6,2],[7,0,5,3,4,8,1,2,6],[7,0,5,3,4,1,8,6,2],[7,0,5,4,3,8,1,2,6],[7,0,5,4,3,1,8,6,2]] : List (List (Fin 9))).filter nineAdjacentPossible = _
  simp only [List.filter_cons,List.filter_nil,nineAdjacentFlag7_0_0, nineAdjacentFlag7_0_1, nineAdjacentFlag7_0_2, nineAdjacentFlag7_0_3, nineAdjacentFlag7_0_4, nineAdjacentFlag7_0_5, nineAdjacentFlag7_0_6, nineAdjacentFlag7_0_7, nineAdjacentFlag7_0_8, nineAdjacentFlag7_0_9, nineAdjacentFlag7_0_10, nineAdjacentFlag7_0_11, nineAdjacentFlag7_0_12, nineAdjacentFlag7_0_13, nineAdjacentFlag7_0_14, nineAdjacentFlag7_0_15, nineAdjacentFlag7_0_16, nineAdjacentFlag7_0_17, nineAdjacentFlag7_0_18, nineAdjacentFlag7_0_19, nineAdjacentFlag7_0_20, nineAdjacentFlag7_0_21, nineAdjacentFlag7_0_22, nineAdjacentFlag7_0_23,Bool.false_eq_true,ite_true,ite_false]
  all_goals rfl

def nineSequentialPair7_0 : List (List (Fin 9)) := []
theorem nineSequentialFilter7_0 : nineTables7_0.filter nineSequentialPossible=nineSequentialPair7_0 := by
  change ([[7,0,1,2,6,8,3,4,5],[7,0,2,1,6,8,3,4,5],[7,0,2,6,1,8,3,4,5],[7,0,1,6,2,8,3,4,5],[7,0,6,1,2,8,3,4,5],[7,0,6,2,1,8,3,4,5],[7,0,1,2,6,3,8,5,4],[7,0,2,1,6,3,8,5,4],[7,0,2,6,1,3,8,5,4],[7,0,1,6,2,3,8,5,4],[7,0,6,1,2,3,8,5,4],[7,0,6,2,1,3,8,5,4],[7,0,3,4,5,8,1,2,6],[7,0,3,4,5,1,8,6,2],[7,0,4,3,5,8,1,2,6],[7,0,4,3,5,1,8,6,2],[7,0,4,5,3,8,1,2,6],[7,0,4,5,3,1,8,6,2],[7,0,3,5,4,8,1,2,6],[7,0,3,5,4,1,8,6,2],[7,0,5,3,4,8,1,2,6],[7,0,5,3,4,1,8,6,2],[7,0,5,4,3,8,1,2,6],[7,0,5,4,3,1,8,6,2]] : List (List (Fin 9))).filter nineSequentialPossible = _
  simp only [List.filter_cons,List.filter_nil,nineSequentialFlag7_0_0, nineSequentialFlag7_0_1, nineSequentialFlag7_0_2, nineSequentialFlag7_0_3, nineSequentialFlag7_0_4, nineSequentialFlag7_0_5, nineSequentialFlag7_0_6, nineSequentialFlag7_0_7, nineSequentialFlag7_0_8, nineSequentialFlag7_0_9, nineSequentialFlag7_0_10, nineSequentialFlag7_0_11, nineSequentialFlag7_0_12, nineSequentialFlag7_0_13, nineSequentialFlag7_0_14, nineSequentialFlag7_0_15, nineSequentialFlag7_0_16, nineSequentialFlag7_0_17, nineSequentialFlag7_0_18, nineSequentialFlag7_0_19, nineSequentialFlag7_0_20, nineSequentialFlag7_0_21, nineSequentialFlag7_0_22, nineSequentialFlag7_0_23,Bool.false_eq_true,ite_true,ite_false]
  all_goals rfl

end ExactPath.TipGap.Finite
