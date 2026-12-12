import ExactPath.TipGapSmallExamples

namespace ExactPath.TipGap.Finite
set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option Elab.async false

def sixTables4_0 : List (List (Fin 6)) := []
theorem sixSearch4_0 : pairTables sixCode 4 0 = sixTables4_0 := by decide +kernel

def sixTables4_1 : List (List (Fin 6)) := [[4,1,2,3,5,0],[4,1,3,2,5,0]]
theorem sixSearch4_1 : pairTables sixCode 4 1 = sixTables4_1 := by decide +kernel

def sixTables4_2 : List (List (Fin 6)) := []
theorem sixSearch4_2 : pairTables sixCode 4 2 = sixTables4_2 := by decide +kernel

def sixTables4_3 : List (List (Fin 6)) := []
theorem sixSearch4_3 : pairTables sixCode 4 3 = sixTables4_3 := by decide +kernel

def sixTables4_4 : List (List (Fin 6)) := []
theorem sixSearch4_4 : pairTables sixCode 4 4 = sixTables4_4 := by decide +kernel

def sixTables4_5 : List (List (Fin 6)) := []
theorem sixSearch4_5 : pairTables sixCode 4 5 = sixTables4_5 := by decide +kernel

def sixTablesAt4 : List (List (Fin 6)) := sixTables4_0 ++ sixTables4_1 ++ sixTables4_2 ++ sixTables4_3 ++ sixTables4_4 ++ sixTables4_5
theorem sixSearchAt4 : (List.finRange 6).flatMap (pairTables sixCode 4) = sixTablesAt4 := by
  simp [List.finRange_succ, sixTablesAt4, sixSearch4_0, sixSearch4_1, sixSearch4_2, sixSearch4_3, sixSearch4_4, sixSearch4_5]

end ExactPath.TipGap.Finite
