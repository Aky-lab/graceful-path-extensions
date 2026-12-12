import ExactPath.TipGapNinePair20
import ExactPath.TipGapNinePair21
import ExactPath.TipGapNinePair23
import ExactPath.TipGapNinePair24
import ExactPath.TipGapNinePair25
import ExactPath.TipGapNinePair26
import ExactPath.TipGapNinePair27
import ExactPath.TipGapNinePair28

namespace ExactPath.TipGap.Finite
set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option Elab.async false

def nineTables2_2 : List (List (Fin 9)) := []
theorem nineSearch2_2 : pairTables nineCode 2 2=nineTables2_2 := by decide +kernel

def nineTablesAt2 : List (List (Fin 9)) := nineTables2_0 ++ nineTables2_1 ++ nineTables2_2 ++ nineTables2_3 ++ nineTables2_4 ++ nineTables2_5 ++ nineTables2_6 ++ nineTables2_7 ++ nineTables2_8
theorem nineSearchAt2 : (List.finRange 9).flatMap (pairTables nineCode 2)=nineTablesAt2 := by
  simp [List.finRange_succ,nineTablesAt2,nineSearch2_0, nineSearch2_1, nineSearch2_2, nineSearch2_3, nineSearch2_4, nineSearch2_5, nineSearch2_6, nineSearch2_7, nineSearch2_8]

end ExactPath.TipGap.Finite
