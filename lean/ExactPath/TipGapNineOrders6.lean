import ExactPath.TipGapNinePair60
import ExactPath.TipGapNinePair61
import ExactPath.TipGapNinePair62
import ExactPath.TipGapNinePair63
import ExactPath.TipGapNinePair64
import ExactPath.TipGapNinePair65
import ExactPath.TipGapNinePair67
import ExactPath.TipGapNinePair68

namespace ExactPath.TipGap.Finite
set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option Elab.async false

def nineTables6_6 : List (List (Fin 9)) := []
theorem nineSearch6_6 : pairTables nineCode 6 6=nineTables6_6 := by decide +kernel

def nineTablesAt6 : List (List (Fin 9)) := nineTables6_0 ++ nineTables6_1 ++ nineTables6_2 ++ nineTables6_3 ++ nineTables6_4 ++ nineTables6_5 ++ nineTables6_6 ++ nineTables6_7 ++ nineTables6_8
theorem nineSearchAt6 : (List.finRange 9).flatMap (pairTables nineCode 6)=nineTablesAt6 := by
  simp [List.finRange_succ,nineTablesAt6,nineSearch6_0, nineSearch6_1, nineSearch6_2, nineSearch6_3, nineSearch6_4, nineSearch6_5, nineSearch6_6, nineSearch6_7, nineSearch6_8]

end ExactPath.TipGap.Finite
