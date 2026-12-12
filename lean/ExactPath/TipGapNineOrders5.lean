import ExactPath.TipGapNinePair50
import ExactPath.TipGapNinePair51
import ExactPath.TipGapNinePair52
import ExactPath.TipGapNinePair53
import ExactPath.TipGapNinePair54
import ExactPath.TipGapNinePair56
import ExactPath.TipGapNinePair57
import ExactPath.TipGapNinePair58

namespace ExactPath.TipGap.Finite
set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option Elab.async false

def nineTables5_5 : List (List (Fin 9)) := []
theorem nineSearch5_5 : pairTables nineCode 5 5=nineTables5_5 := by decide +kernel

def nineTablesAt5 : List (List (Fin 9)) := nineTables5_0 ++ nineTables5_1 ++ nineTables5_2 ++ nineTables5_3 ++ nineTables5_4 ++ nineTables5_5 ++ nineTables5_6 ++ nineTables5_7 ++ nineTables5_8
theorem nineSearchAt5 : (List.finRange 9).flatMap (pairTables nineCode 5)=nineTablesAt5 := by
  simp [List.finRange_succ,nineTablesAt5,nineSearch5_0, nineSearch5_1, nineSearch5_2, nineSearch5_3, nineSearch5_4, nineSearch5_5, nineSearch5_6, nineSearch5_7, nineSearch5_8]

end ExactPath.TipGap.Finite
