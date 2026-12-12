import ExactPath.TipGapSmallExamples

namespace ExactPath.TipGap.Finite
set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option Elab.async false

def sixTables2_0 : List (List (Fin 6)) := []
theorem sixSearch2_0 : pairTables sixCode 2 0 = sixTables2_0 := by decide +kernel

def sixTables2_1 : List (List (Fin 6)) := []
theorem sixSearch2_1 : pairTables sixCode 2 1 = sixTables2_1 := by decide +kernel

def sixTables2_2 : List (List (Fin 6)) := []
theorem sixSearch2_2 : pairTables sixCode 2 2 = sixTables2_2 := by decide +kernel

def sixTables2_3 : List (List (Fin 6)) := []
theorem sixSearch2_3 : pairTables sixCode 2 3 = sixTables2_3 := by decide +kernel

def sixTables2_4 : List (List (Fin 6)) := []
theorem sixSearch2_4 : pairTables sixCode 2 4 = sixTables2_4 := by decide +kernel

def sixTables2_5 : List (List (Fin 6)) := []
theorem sixSearch2_5 : pairTables sixCode 2 5 = sixTables2_5 := by decide +kernel

def sixTablesAt2 : List (List (Fin 6)) := sixTables2_0 ++ sixTables2_1 ++ sixTables2_2 ++ sixTables2_3 ++ sixTables2_4 ++ sixTables2_5
theorem sixSearchAt2 : (List.finRange 6).flatMap (pairTables sixCode 2) = sixTablesAt2 := by
  simp [List.finRange_succ, sixTablesAt2, sixSearch2_0, sixSearch2_1, sixSearch2_2, sixSearch2_3, sixSearch2_4, sixSearch2_5]

end ExactPath.TipGap.Finite
