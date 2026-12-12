import ExactPath.PathPacketIndexedLayouts
import ExactPath.OrderedSchedulingIndexedExamples

namespace ExactPath.QuotientPacket.LayoutCode.Examples

def pointEncoding : RootedEdgeEncoding (⊥ : SimpleGraph (Fin 1)) 0 where
  parent _ := 0
  rank _ := 0
  rank_injective := fun _ _ _ => Subsingleton.elim _ _
  root_rank := rfl
  parent_root := rfl
  parent_lt v hv := False.elim (hv (Subsingleton.elim _ _))
  adj_iff v w := by simp [Subsingleton.elim v 0,Subsingleton.elim w 0]

example : decideAny pointEncoding (fun _ => 2) (by decide) 0=true := by decide
example : decideAnyEventual pointEncoding (fun _ => 2) (by decide)=true := by decide

-- These evaluations additionally check that the all-layout definitions compile.
/-- info: true -/
#guard_msgs in
#eval decideAny pointEncoding (fun _ => 2) (by decide) 0

/-- info: true -/
#guard_msgs in
#eval decideAnyEventual pointEncoding (fun _ => 2) (by decide)


theorem pointTree : (⊥ : SimpleGraph (Fin 1)).IsTree := by
  apply SimpleGraph.isTree_iff_connected_and_card.mpr
  refine ⟨SimpleGraph.connected_bot_iff.mpr ⟨inferInstance,inferInstance⟩,?_⟩
  simp

example : indexedLayouts (⊥ : SimpleGraph (Fin 1)) pointTree
    (fun _ => 2) (by decide) 0=true := by decide
example : indexedLayoutsEventual (⊥ : SimpleGraph (Fin 1)) pointTree
    (fun _ => 2) (by decide)=true := by decide

/-- info: true -/
#guard_msgs in
#eval indexedLayoutsEventual (⊥ : SimpleGraph (Fin 1)) pointTree
  (fun _ => 2) (by decide)


/-- info: true -/
#guard_msgs in
#eval indexedLayoutsEventual (⊤ : SimpleGraph (Fin 2))
  OrderedPattern.Scheduling.IndexedExamples.edgeTree (fun _ => 2) (by decide)

end ExactPath.QuotientPacket.LayoutCode.Examples
