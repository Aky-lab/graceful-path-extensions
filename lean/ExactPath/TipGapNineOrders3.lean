import ExactPath.TipGapNinePair30
import ExactPath.TipGapNinePair31
import ExactPath.TipGapNinePair32
import ExactPath.TipGapNinePair34
import ExactPath.TipGapNinePair35
import ExactPath.TipGapNinePair36
import ExactPath.TipGapNinePair37
import ExactPath.TipGapNinePair38

namespace ExactPath.TipGap.Finite
set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option Elab.async false

def nineTables3_3 : List (List (Fin 9)) := []
theorem nineSearch3_3 : pairTables nineCode 3 3=nineTables3_3 := by decide +kernel

def nineTablesAt3 : List (List (Fin 9)) := nineTables3_0 ++ nineTables3_1 ++ nineTables3_2 ++ nineTables3_3 ++ nineTables3_4 ++ nineTables3_5 ++ nineTables3_6 ++ nineTables3_7 ++ nineTables3_8
theorem nineSearchAt3 : (List.finRange 9).flatMap (pairTables nineCode 3)=nineTablesAt3 := by
  simp [List.finRange_succ,nineTablesAt3,nineSearch3_0, nineSearch3_1, nineSearch3_2, nineSearch3_3, nineSearch3_4, nineSearch3_5, nineSearch3_6, nineSearch3_7, nineSearch3_8]

end ExactPath.TipGap.Finite
