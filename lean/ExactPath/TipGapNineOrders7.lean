import ExactPath.TipGapNinePair70
import ExactPath.TipGapNinePair71
import ExactPath.TipGapNinePair72
import ExactPath.TipGapNinePair73
import ExactPath.TipGapNinePair74
import ExactPath.TipGapNinePair75
import ExactPath.TipGapNinePair76
import ExactPath.TipGapNinePair78

namespace ExactPath.TipGap.Finite
set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option Elab.async false

def nineTables7_7 : List (List (Fin 9)) := []
theorem nineSearch7_7 : pairTables nineCode 7 7=nineTables7_7 := by decide +kernel

def nineTablesAt7 : List (List (Fin 9)) := nineTables7_0 ++ nineTables7_1 ++ nineTables7_2 ++ nineTables7_3 ++ nineTables7_4 ++ nineTables7_5 ++ nineTables7_6 ++ nineTables7_7 ++ nineTables7_8
theorem nineSearchAt7 : (List.finRange 9).flatMap (pairTables nineCode 7)=nineTablesAt7 := by
  simp [List.finRange_succ,nineTablesAt7,nineSearch7_0, nineSearch7_1, nineSearch7_2, nineSearch7_3, nineSearch7_4, nineSearch7_5, nineSearch7_6, nineSearch7_7, nineSearch7_8]

end ExactPath.TipGap.Finite
