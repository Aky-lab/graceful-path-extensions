import ExactPath.TipGapSmallExamples

namespace ExactPath.TipGap.Finite
set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option Elab.async false

def sixTables5_0 : List (List (Fin 6)) := []
theorem sixSearch5_0 : pairTables sixCode 5 0 = sixTables5_0 := by decide +kernel

def sixTables5_1 : List (List (Fin 6)) := [[5,1,0,2,3,4],[5,1,2,0,3,4]]
theorem sixSearch5_1 : pairTables sixCode 5 1 = sixTables5_1 := by decide +kernel

def sixTables5_2 : List (List (Fin 6)) := [[5,2,0,1,4,3],[5,2,1,0,4,3]]
theorem sixSearch5_2 : pairTables sixCode 5 2 = sixTables5_2 := by decide +kernel

def sixTables5_3 : List (List (Fin 6)) := []
theorem sixSearch5_3 : pairTables sixCode 5 3 = sixTables5_3 := by decide +kernel

def sixTables5_4 : List (List (Fin 6)) := []
theorem sixSearch5_4 : pairTables sixCode 5 4 = sixTables5_4 := by decide +kernel

def sixTables5_5 : List (List (Fin 6)) := []
theorem sixSearch5_5 : pairTables sixCode 5 5 = sixTables5_5 := by decide +kernel

def sixTablesAt5 : List (List (Fin 6)) := sixTables5_0 ++ sixTables5_1 ++ sixTables5_2 ++ sixTables5_3 ++ sixTables5_4 ++ sixTables5_5
theorem sixSearchAt5 : (List.finRange 6).flatMap (pairTables sixCode 5) = sixTablesAt5 := by
  simp [List.finRange_succ, sixTablesAt5, sixSearch5_0, sixSearch5_1, sixSearch5_2, sixSearch5_3, sixSearch5_4, sixSearch5_5]

end ExactPath.TipGap.Finite
