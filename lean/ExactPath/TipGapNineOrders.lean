import ExactPath.TipGapFiniteOrderNodup
import ExactPath.TipGapNineOrders0
import ExactPath.TipGapNineOrders1
import ExactPath.TipGapNineOrders2
import ExactPath.TipGapNineOrders3
import ExactPath.TipGapNineOrders4
import ExactPath.TipGapNineOrders5
import ExactPath.TipGapNineOrders6
import ExactPath.TipGapNineOrders7
import ExactPath.TipGapNineOrders8

namespace ExactPath.TipGap.Finite
set_option maxHeartbeats 0
set_option maxRecDepth 100000

def nineOrders : List (List (Fin 9)) := nineTablesAt0 ++ nineTablesAt1 ++ nineTablesAt2 ++ nineTablesAt3 ++ nineTablesAt4 ++ nineTablesAt5 ++ nineTablesAt6 ++ nineTablesAt7 ++ nineTablesAt8
theorem nineOrders_exact : countedTables nineCode = nineOrders := by
  change ([0,1,2,3,4,5,6,7,8] : List (Fin 9)).flatMap (fun a =>
    (List.finRange 9).flatMap (pairTables nineCode a)) = _
  simp only [List.flatMap_cons, List.flatMap_nil, nineSearchAt0, nineSearchAt1, nineSearchAt2, nineSearchAt3, nineSearchAt4, nineSearchAt5, nineSearchAt6, nineSearchAt7, nineSearchAt8, List.append_nil]
  rfl

theorem nineOrders_nodup : nineOrders.Nodup := by
  rw [← nineOrders_exact]
  exact countedTables_nodup nineCode
theorem nineOrders_count : nineOrders.length = 360 := by decide +kernel

end ExactPath.TipGap.Finite
