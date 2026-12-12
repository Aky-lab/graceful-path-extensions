import ExactPath.TipGapNineMoveFlags50

namespace ExactPath.TipGap.Finite
set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option Elab.async false


def nineJointPair5_0 : List (List (Fin 9)) := []
theorem nineJointFilter5_0 : nineTables5_0.filter nineJointPossible=nineJointPair5_0 := by
  change ([[5,0,2,3,6,7,8,1,4],[5,0,3,2,6,7,8,1,4],[5,0,3,6,2,7,8,1,4],[5,0,1,3,6,7,8,4,2],[5,0,3,1,6,7,8,4,2],[5,0,3,6,1,7,8,4,2],[5,0,2,6,3,7,8,1,4],[5,0,6,2,3,7,8,1,4],[5,0,6,3,2,7,8,1,4],[5,0,1,6,3,7,8,4,2],[5,0,6,1,3,7,8,4,2],[5,0,6,3,1,7,8,4,2],[5,0,2,3,6,8,7,4,1],[5,0,3,2,6,8,7,4,1],[5,0,3,6,2,8,7,4,1],[5,0,1,3,6,8,7,2,4],[5,0,3,1,6,8,7,2,4],[5,0,3,6,1,8,7,2,4],[5,0,2,6,3,8,7,4,1],[5,0,6,2,3,8,7,4,1],[5,0,6,3,2,8,7,4,1],[5,0,1,6,3,8,7,2,4],[5,0,6,1,3,8,7,2,4],[5,0,6,3,1,8,7,2,4]] : List (List (Fin 9))).filter nineJointPossible = _
  simp only [List.filter_cons,List.filter_nil,nineJointFlag5_0_0, nineJointFlag5_0_1, nineJointFlag5_0_2, nineJointFlag5_0_3, nineJointFlag5_0_4, nineJointFlag5_0_5, nineJointFlag5_0_6, nineJointFlag5_0_7, nineJointFlag5_0_8, nineJointFlag5_0_9, nineJointFlag5_0_10, nineJointFlag5_0_11, nineJointFlag5_0_12, nineJointFlag5_0_13, nineJointFlag5_0_14, nineJointFlag5_0_15, nineJointFlag5_0_16, nineJointFlag5_0_17, nineJointFlag5_0_18, nineJointFlag5_0_19, nineJointFlag5_0_20, nineJointFlag5_0_21, nineJointFlag5_0_22, nineJointFlag5_0_23,Bool.false_eq_true,ite_true,ite_false]
  all_goals rfl

def nineAdjacentPair5_0 : List (List (Fin 9)) := []
theorem nineAdjacentFilter5_0 : nineTables5_0.filter nineAdjacentPossible=nineAdjacentPair5_0 := by
  change ([[5,0,2,3,6,7,8,1,4],[5,0,3,2,6,7,8,1,4],[5,0,3,6,2,7,8,1,4],[5,0,1,3,6,7,8,4,2],[5,0,3,1,6,7,8,4,2],[5,0,3,6,1,7,8,4,2],[5,0,2,6,3,7,8,1,4],[5,0,6,2,3,7,8,1,4],[5,0,6,3,2,7,8,1,4],[5,0,1,6,3,7,8,4,2],[5,0,6,1,3,7,8,4,2],[5,0,6,3,1,7,8,4,2],[5,0,2,3,6,8,7,4,1],[5,0,3,2,6,8,7,4,1],[5,0,3,6,2,8,7,4,1],[5,0,1,3,6,8,7,2,4],[5,0,3,1,6,8,7,2,4],[5,0,3,6,1,8,7,2,4],[5,0,2,6,3,8,7,4,1],[5,0,6,2,3,8,7,4,1],[5,0,6,3,2,8,7,4,1],[5,0,1,6,3,8,7,2,4],[5,0,6,1,3,8,7,2,4],[5,0,6,3,1,8,7,2,4]] : List (List (Fin 9))).filter nineAdjacentPossible = _
  simp only [List.filter_cons,List.filter_nil,nineAdjacentFlag5_0_0, nineAdjacentFlag5_0_1, nineAdjacentFlag5_0_2, nineAdjacentFlag5_0_3, nineAdjacentFlag5_0_4, nineAdjacentFlag5_0_5, nineAdjacentFlag5_0_6, nineAdjacentFlag5_0_7, nineAdjacentFlag5_0_8, nineAdjacentFlag5_0_9, nineAdjacentFlag5_0_10, nineAdjacentFlag5_0_11, nineAdjacentFlag5_0_12, nineAdjacentFlag5_0_13, nineAdjacentFlag5_0_14, nineAdjacentFlag5_0_15, nineAdjacentFlag5_0_16, nineAdjacentFlag5_0_17, nineAdjacentFlag5_0_18, nineAdjacentFlag5_0_19, nineAdjacentFlag5_0_20, nineAdjacentFlag5_0_21, nineAdjacentFlag5_0_22, nineAdjacentFlag5_0_23,Bool.false_eq_true,ite_true,ite_false]
  all_goals rfl

def nineSequentialPair5_0 : List (List (Fin 9)) := []
theorem nineSequentialFilter5_0 : nineTables5_0.filter nineSequentialPossible=nineSequentialPair5_0 := by
  change ([[5,0,2,3,6,7,8,1,4],[5,0,3,2,6,7,8,1,4],[5,0,3,6,2,7,8,1,4],[5,0,1,3,6,7,8,4,2],[5,0,3,1,6,7,8,4,2],[5,0,3,6,1,7,8,4,2],[5,0,2,6,3,7,8,1,4],[5,0,6,2,3,7,8,1,4],[5,0,6,3,2,7,8,1,4],[5,0,1,6,3,7,8,4,2],[5,0,6,1,3,7,8,4,2],[5,0,6,3,1,7,8,4,2],[5,0,2,3,6,8,7,4,1],[5,0,3,2,6,8,7,4,1],[5,0,3,6,2,8,7,4,1],[5,0,1,3,6,8,7,2,4],[5,0,3,1,6,8,7,2,4],[5,0,3,6,1,8,7,2,4],[5,0,2,6,3,8,7,4,1],[5,0,6,2,3,8,7,4,1],[5,0,6,3,2,8,7,4,1],[5,0,1,6,3,8,7,2,4],[5,0,6,1,3,8,7,2,4],[5,0,6,3,1,8,7,2,4]] : List (List (Fin 9))).filter nineSequentialPossible = _
  simp only [List.filter_cons,List.filter_nil,nineSequentialFlag5_0_0, nineSequentialFlag5_0_1, nineSequentialFlag5_0_2, nineSequentialFlag5_0_3, nineSequentialFlag5_0_4, nineSequentialFlag5_0_5, nineSequentialFlag5_0_6, nineSequentialFlag5_0_7, nineSequentialFlag5_0_8, nineSequentialFlag5_0_9, nineSequentialFlag5_0_10, nineSequentialFlag5_0_11, nineSequentialFlag5_0_12, nineSequentialFlag5_0_13, nineSequentialFlag5_0_14, nineSequentialFlag5_0_15, nineSequentialFlag5_0_16, nineSequentialFlag5_0_17, nineSequentialFlag5_0_18, nineSequentialFlag5_0_19, nineSequentialFlag5_0_20, nineSequentialFlag5_0_21, nineSequentialFlag5_0_22, nineSequentialFlag5_0_23,Bool.false_eq_true,ite_true,ite_false]
  all_goals rfl

end ExactPath.TipGap.Finite
