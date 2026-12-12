import ExactPath.TipGapRootedTheorem
import ExactPath.TipGapSixCountCertificates
import ExactPath.TipGapSmallWitnesses

namespace ExactPath.TipGap.Finite

/-- Exact coverage of the six-vertex checker example, with all named vertices. -/
theorem six_orders_complete (f : GracefulLabeling (codeGraph sixCode) 5) :
    List.ofFn f.label∈sixOrders := by
  rw [← sixOrders_exact]
  exact countedTables_complete (by omega) sixCode_good f

theorem six_orders_sound {t : List (Fin 6)} (ht : t∈sixOrders) :
    ∃ f : GracefulLabeling (codeGraph sixCode) 5, List.ofFn f.label=t := by
  apply countedTables_sound sixCode_good
  rwa [sixOrders_exact]

theorem six_no_encoded_sequential : ¬EncodedSequential sixCode 1 := by
  rintro ⟨f,h,t,F,H,hF,hH⟩
  have hh := sequentialTables_complete (by omega) sixCode_good 1 f h t F H hF hH
  rw [six_sequential_empty] at hh
  simp at hh

theorem six_no_literal_sequential : ¬HasSequential (codeGraph sixCode) 1 :=
  fun h => six_no_encoded_sequential (literal_sequential_encoded sixCode_good 1 h)

/-- The lower bound six is attained by the literal source example. -/
theorem six_vertex_sequential_minimum :
    (codeGraph sixCode).IsTree ∧ ¬HasSequential (codeGraph sixCode) 1 :=
  ⟨sixCode_tree,six_no_literal_sequential⟩

theorem six_named_order_totals :
    sixOrders.length=12 ∧ (firstRecords sixCode 1).length=16 ∧ sequentialTables sixCode 1=[] :=
  ⟨sixOrders_count,six_first_record_count,six_sequential_empty⟩

end ExactPath.TipGap.Finite
