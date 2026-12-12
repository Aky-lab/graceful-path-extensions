import ExactPath.TipGapSixOrders0
import ExactPath.TipGapSixOrders1
import ExactPath.TipGapSixOrders2
import ExactPath.TipGapSixOrders3
import ExactPath.TipGapSixOrders4
import ExactPath.TipGapSixOrders5

namespace ExactPath.TipGap.Finite
set_option maxHeartbeats 0
set_option maxRecDepth 100000

def sixOrders : List (List (Fin 6)) := sixTablesAt0 ++ sixTablesAt1 ++ sixTablesAt2 ++ sixTablesAt3 ++ sixTablesAt4 ++ sixTablesAt5
theorem sixOrders_exact : countedTables sixCode = sixOrders := by
  change ([0,1,2,3,4,5] : List (Fin 6)).flatMap (fun a =>
    (List.finRange 6).flatMap (pairTables sixCode a)) = _
  simp only [List.flatMap_cons, List.flatMap_nil, sixSearchAt0, sixSearchAt1, sixSearchAt2, sixSearchAt3, sixSearchAt4, sixSearchAt5, List.append_nil]
  rfl

theorem sixOrders_nodup : sixOrders.Nodup := by decide +kernel
theorem sixOrders_count : sixOrders.length = 12 := by decide +kernel

end ExactPath.TipGap.Finite
