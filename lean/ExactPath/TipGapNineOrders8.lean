import ExactPath.TipGapNinePair80
import ExactPath.TipGapNinePair81
import ExactPath.TipGapNinePair82
import ExactPath.TipGapNinePair83
import ExactPath.TipGapNinePair84
import ExactPath.TipGapNinePair85
import ExactPath.TipGapNinePair86
import ExactPath.TipGapNinePair87

namespace ExactPath.TipGap.Finite
set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option Elab.async false

def nineTables8_8 : List (List (Fin 9)) := []
theorem nineSearch8_8 : pairTables nineCode 8 8=nineTables8_8 := by decide +kernel

def nineTablesAt8 : List (List (Fin 9)) := nineTables8_0 ++ nineTables8_1 ++ nineTables8_2 ++ nineTables8_3 ++ nineTables8_4 ++ nineTables8_5 ++ nineTables8_6 ++ nineTables8_7 ++ nineTables8_8
theorem nineSearchAt8 : (List.finRange 9).flatMap (pairTables nineCode 8)=nineTablesAt8 := by
  simp [List.finRange_succ,nineTablesAt8,nineSearch8_0, nineSearch8_1, nineSearch8_2, nineSearch8_3, nineSearch8_4, nineSearch8_5, nineSearch8_6, nineSearch8_7, nineSearch8_8]

end ExactPath.TipGap.Finite
