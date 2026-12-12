import ExactPath.TipGapSixThresholdTable

namespace ExactPath.TipGap.Finite
open RegularGap
set_option maxHeartbeats 0
set_option Elab.async false

def sixCaseRanks : Fin 3 → Fin 6 → Fin 6 :=
  ![![0,3,4,5,1,2], ![0,4,3,5,2,1], ![1,4,2,3,0,5]]

/-- The two source symmetries are literally rank complement and exchange of
named twin vertices2 and3; all other vertex identities stay fixed. -/
def sixOrbitTable (f : Fin 6 → Fin 6) (complement twins : Bool) : List (Fin 6) :=
  List.ofFn fun v =>
    let w := if twins then Equiv.swap 2 3 v else v
    if complement then Fin.rev (f w) else f w

def sixFirstOrbit (r : Fin 4) (complement twins : Bool) : List (Fin 6) × ℕ :=
  (sixOrbitTable (sixTableRanks r) complement twins,
    if complement then 6-(sixTableGap r).val else (sixTableGap r).val)

theorem sixOrders_three_cases : ∀ t∈sixOrders,
    ∃ i : Fin 3, ∃ complement twins : Bool, t=sixOrbitTable (sixCaseRanks i) complement twins := by
  decide +kernel

/-- Every actual initial graceful order is in one of the three displayed
source cases, with only the two explicitly stated symmetries. -/
theorem six_graceful_three_cases (f : GracefulLabeling (codeGraph sixCode) 5) :
    ∃ i : Fin 3, ∃ complement twins : Bool,
      List.ofFn f.label=sixOrbitTable (sixCaseRanks i) complement twins :=
  sixOrders_three_cases _ (six_orders_complete f)

theorem six_first_records_table_cases (record : List (Fin 6) × ℕ) :
    record∈firstRecords sixCode 1 ↔
      ∃ r : Fin 4, ∃ complement twins : Bool, record=sixFirstOrbit r complement twins := by
  have hforward : ∀ rec∈firstRecords sixCode 1,
      ∃ r : Fin 4, ∃ complement twins : Bool, rec=sixFirstOrbit r complement twins := by
    rw [firstRecords,sixOrders_exact]
    decide +kernel
  have hback : ∀ r complement twins, sixFirstOrbit r complement twins∈firstRecords sixCode 1 := by
    rw [firstRecords,sixOrders_exact]
    decide +kernel
  constructor
  · exact hforward record
  · rintro ⟨r,c,t,rfl⟩
    exact hback r c t

end ExactPath.TipGap.Finite
