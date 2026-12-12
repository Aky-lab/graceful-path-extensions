import ExactPath.TipGapSmallExamples

namespace ExactPath.TipGap.Finite
set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option Elab.async false

def sixTables0_0 : List (List (Fin 6)) := []
theorem sixSearch0_0 : pairTables sixCode 0 0 = sixTables0_0 := by decide +kernel

def sixTables0_1 : List (List (Fin 6)) := []
theorem sixSearch0_1 : pairTables sixCode 0 1 = sixTables0_1 := by decide +kernel

def sixTables0_2 : List (List (Fin 6)) := []
theorem sixSearch0_2 : pairTables sixCode 0 2 = sixTables0_2 := by decide +kernel

def sixTables0_3 : List (List (Fin 6)) := [[0,3,4,5,1,2],[0,3,5,4,1,2]]
theorem sixSearch0_3 : pairTables sixCode 0 3 = sixTables0_3 := by decide +kernel

def sixTables0_4 : List (List (Fin 6)) := [[0,4,3,5,2,1],[0,4,5,3,2,1]]
theorem sixSearch0_4 : pairTables sixCode 0 4 = sixTables0_4 := by decide +kernel

def sixTables0_5 : List (List (Fin 6)) := []
theorem sixSearch0_5 : pairTables sixCode 0 5 = sixTables0_5 := by decide +kernel

def sixTablesAt0 : List (List (Fin 6)) := sixTables0_0 ++ sixTables0_1 ++ sixTables0_2 ++ sixTables0_3 ++ sixTables0_4 ++ sixTables0_5
theorem sixSearchAt0 : (List.finRange 6).flatMap (pairTables sixCode 0) = sixTablesAt0 := by
  simp [List.finRange_succ, sixTablesAt0, sixSearch0_0, sixSearch0_1, sixSearch0_2, sixSearch0_3, sixSearch0_4, sixSearch0_5]

end ExactPath.TipGap.Finite
