import ExactPath.TipGapSixOrders
import ExactPath.TipGapFiniteSuccessCounts

namespace ExactPath.TipGap.Finite
set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option Elab.async false

theorem six_first_record_count : (firstRecords sixCode 1).length=16 := by
  rw [firstRecords,sixOrders_exact]
  decide +kernel

theorem six_first_records_nodup : (firstRecords sixCode 1).Nodup := by
  rw [firstRecords,sixOrders_exact]
  decide +kernel

theorem six_sequential_empty : sequentialTables sixCode 1=[] := by
  rw [sequentialTables,sixOrders_exact]
  decide +kernel


end ExactPath.TipGap.Finite
