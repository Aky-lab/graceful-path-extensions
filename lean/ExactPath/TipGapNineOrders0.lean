import ExactPath.TipGapNinePair01
import ExactPath.TipGapNinePair02
import ExactPath.TipGapNinePair03
import ExactPath.TipGapNinePair04
import ExactPath.TipGapNinePair05
import ExactPath.TipGapNinePair06
import ExactPath.TipGapNinePair07
import ExactPath.TipGapNinePair08

namespace ExactPath.TipGap.Finite
set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option Elab.async false

def nineTables0_0 : List (List (Fin 9)) := []
theorem nineSearch0_0 : pairTables nineCode 0 0=nineTables0_0 := by decide +kernel

def nineTablesAt0 : List (List (Fin 9)) := nineTables0_0 ++ nineTables0_1 ++ nineTables0_2 ++ nineTables0_3 ++ nineTables0_4 ++ nineTables0_5 ++ nineTables0_6 ++ nineTables0_7 ++ nineTables0_8
theorem nineSearchAt0 : (List.finRange 9).flatMap (pairTables nineCode 0)=nineTablesAt0 := by
  simp [List.finRange_succ,nineTablesAt0,nineSearch0_0, nineSearch0_1, nineSearch0_2, nineSearch0_3, nineSearch0_4, nineSearch0_5, nineSearch0_6, nineSearch0_7, nineSearch0_8]

end ExactPath.TipGap.Finite
