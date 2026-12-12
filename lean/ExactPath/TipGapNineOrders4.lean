import ExactPath.TipGapNinePair40
import ExactPath.TipGapNinePair41
import ExactPath.TipGapNinePair42
import ExactPath.TipGapNinePair43
import ExactPath.TipGapNinePair45
import ExactPath.TipGapNinePair46
import ExactPath.TipGapNinePair47
import ExactPath.TipGapNinePair48

namespace ExactPath.TipGap.Finite
set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option Elab.async false

def nineTables4_4 : List (List (Fin 9)) := []
theorem nineSearch4_4 : pairTables nineCode 4 4=nineTables4_4 := by decide +kernel

def nineTablesAt4 : List (List (Fin 9)) := nineTables4_0 ++ nineTables4_1 ++ nineTables4_2 ++ nineTables4_3 ++ nineTables4_4 ++ nineTables4_5 ++ nineTables4_6 ++ nineTables4_7 ++ nineTables4_8
theorem nineSearchAt4 : (List.finRange 9).flatMap (pairTables nineCode 4)=nineTablesAt4 := by
  simp [List.finRange_succ,nineTablesAt4,nineSearch4_0, nineSearch4_1, nineSearch4_2, nineSearch4_3, nineSearch4_4, nineSearch4_5, nineSearch4_6, nineSearch4_7, nineSearch4_8]

end ExactPath.TipGap.Finite
