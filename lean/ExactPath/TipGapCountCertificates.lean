import ExactPath.TipGapCertificate
import ExactPath.TipGapInsertionExact

namespace ExactPath.TipGap
set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option Elab.async false

theorem representatives_nodup : representatives.Nodup := by decide +kernel

theorem representatives_length : representatives.length = 48 := by decide +kernel

theorem representatives_valid :
    representatives.all (fun c => decide (CoreGraceful c)) = true := by decide +kernel

/-- The number of first insertion positions, counted once per core. -/
def firstCoreRecords : List (Core × ℕ) :=
  representatives.flatMap fun c =>
    ((List.range 11).filter (fun h => (firstLengths c h).Nodup)).map (fun h => (c,h))

theorem first_core_record_count : firstCoreRecords.length = 16 := by decide +kernel

/-- Core orders admitting some separated or adjacent simultaneous insertion. -/
def jointCores : List Core :=
  representatives.filter fun c => (List.range 12).any fun x =>
    (List.range 12).any fun y => decide (x ≠ y ∧ Joint c x y)

theorem joint_core_order_count : jointCores.length = 6 := by decide +kernel


end ExactPath.TipGap
