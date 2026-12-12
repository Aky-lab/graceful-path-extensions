import ExactPath.TipGapSmallExamples

namespace ExactPath.TipGap.Finite
set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option Elab.async false

def sixTables1_0 : List (List (Fin 6)) := []
theorem sixSearch1_0 : pairTables sixCode 1 0 = sixTables1_0 := by decide +kernel

def sixTables1_1 : List (List (Fin 6)) := []
theorem sixSearch1_1 : pairTables sixCode 1 1 = sixTables1_1 := by decide +kernel

def sixTables1_2 : List (List (Fin 6)) := []
theorem sixSearch1_2 : pairTables sixCode 1 2 = sixTables1_2 := by decide +kernel

def sixTables1_3 : List (List (Fin 6)) := []
theorem sixSearch1_3 : pairTables sixCode 1 3 = sixTables1_3 := by decide +kernel

def sixTables1_4 : List (List (Fin 6)) := [[1,4,2,3,0,5],[1,4,3,2,0,5]]
theorem sixSearch1_4 : pairTables sixCode 1 4 = sixTables1_4 := by decide +kernel

def sixTables1_5 : List (List (Fin 6)) := []
theorem sixSearch1_5 : pairTables sixCode 1 5 = sixTables1_5 := by decide +kernel

def sixTablesAt1 : List (List (Fin 6)) := sixTables1_0 ++ sixTables1_1 ++ sixTables1_2 ++ sixTables1_3 ++ sixTables1_4 ++ sixTables1_5
theorem sixSearchAt1 : (List.finRange 6).flatMap (pairTables sixCode 1) = sixTablesAt1 := by
  simp [List.finRange_succ, sixTablesAt1, sixSearch1_0, sixSearch1_1, sixSearch1_2, sixSearch1_3, sixSearch1_4, sixSearch1_5]

end ExactPath.TipGap.Finite
