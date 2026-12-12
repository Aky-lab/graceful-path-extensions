import ExactPath.TipGapSmallExamples

namespace ExactPath.TipGap.Finite
set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option Elab.async false

def sixTables3_0 : List (List (Fin 6)) := []
theorem sixSearch3_0 : pairTables sixCode 3 0 = sixTables3_0 := by decide +kernel

def sixTables3_1 : List (List (Fin 6)) := []
theorem sixSearch3_1 : pairTables sixCode 3 1 = sixTables3_1 := by decide +kernel

def sixTables3_2 : List (List (Fin 6)) := []
theorem sixSearch3_2 : pairTables sixCode 3 2 = sixTables3_2 := by decide +kernel

def sixTables3_3 : List (List (Fin 6)) := []
theorem sixSearch3_3 : pairTables sixCode 3 3 = sixTables3_3 := by decide +kernel

def sixTables3_4 : List (List (Fin 6)) := []
theorem sixSearch3_4 : pairTables sixCode 3 4 = sixTables3_4 := by decide +kernel

def sixTables3_5 : List (List (Fin 6)) := []
theorem sixSearch3_5 : pairTables sixCode 3 5 = sixTables3_5 := by decide +kernel

def sixTablesAt3 : List (List (Fin 6)) := sixTables3_0 ++ sixTables3_1 ++ sixTables3_2 ++ sixTables3_3 ++ sixTables3_4 ++ sixTables3_5
theorem sixSearchAt3 : (List.finRange 6).flatMap (pairTables sixCode 3) = sixTablesAt3 := by
  simp [List.finRange_succ, sixTablesAt3, sixSearch3_0, sixSearch3_1, sixSearch3_2, sixSearch3_3, sixSearch3_4, sixSearch3_5]

end ExactPath.TipGap.Finite
