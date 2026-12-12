import ExactPath.OrderedSchedulingIndexedTarget

/-! # Kernel-checked tests from bare adjacency, without parent input -/
namespace ExactPath.OrderedPattern.Scheduling.IndexedExamples

theorem edgeTree : (⊤ : SimpleGraph (Fin 2)).IsTree := by
  apply SimpleGraph.isTree_iff_connected_and_card.mpr
  refine ⟨SimpleGraph.connected_top, ?_⟩
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
  decide +kernel

example : indexedMarginCheck (⊤ : SimpleGraph (Fin 2)) edgeTree (fun _ => 1) 1 = true := by
  decide +kernel

example : indexedPacketCheck (⊤ : SimpleGraph (Fin 2)) edgeTree (fun _ => 1) = true := by
  decide +kernel

example : indexedPacketCheck (⊤ : SimpleGraph (Fin 2)) edgeTree (fun _ => 0) = false := by
  decide +kernel

end ExactPath.OrderedPattern.Scheduling.IndexedExamples
