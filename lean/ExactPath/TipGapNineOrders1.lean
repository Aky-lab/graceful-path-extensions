import ExactPath.TipGapNinePair10
import ExactPath.TipGapNinePair12
import ExactPath.TipGapNinePair13
import ExactPath.TipGapNinePair14
import ExactPath.TipGapNinePair15
import ExactPath.TipGapNinePair16
import ExactPath.TipGapNinePair17
import ExactPath.TipGapNinePair18

namespace ExactPath.TipGap.Finite
set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option Elab.async false

def nineTables1_1 : List (List (Fin 9)) := []
theorem nineSearch1_1 : pairTables nineCode 1 1=nineTables1_1 := by decide +kernel

def nineTablesAt1 : List (List (Fin 9)) := nineTables1_0 ++ nineTables1_1 ++ nineTables1_2 ++ nineTables1_3 ++ nineTables1_4 ++ nineTables1_5 ++ nineTables1_6 ++ nineTables1_7 ++ nineTables1_8
theorem nineSearchAt1 : (List.finRange 9).flatMap (pairTables nineCode 1)=nineTablesAt1 := by
  simp [List.finRange_succ,nineTablesAt1,nineSearch1_0, nineSearch1_1, nineSearch1_2, nineSearch1_3, nineSearch1_4, nineSearch1_5, nineSearch1_6, nineSearch1_7, nineSearch1_8]

end ExactPath.TipGap.Finite
