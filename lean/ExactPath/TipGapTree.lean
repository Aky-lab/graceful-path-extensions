import ExactPath.TipGapRealization
import ExactPath.TipGapInsertionExact

namespace ExactPath.TipGap

instance : DecidableRel oneGraph.Adj := fun x y =>
  inferInstanceAs (Decidable ((∃ i, oneEdge i = s(x,y)) ∧ x ≠ y))

instance : DecidableRel twoGraph.Adj := fun x y =>
  inferInstanceAs (Decidable ((∃ i, twoEdge i = s(x,y)) ∧ x ≠ y))

theorem tenGraph_connected : tenGraph.Connected := by
  have h0_1 := (show tenGraph.Adj 0 1 from by decide).reachable
  have h1_2 := (show tenGraph.Adj 1 2 from by decide).reachable
  have h1_3 := (show tenGraph.Adj 1 3 from by decide).reachable
  have h2_4 := (show tenGraph.Adj 2 4 from by decide).reachable
  have h3_5 := (show tenGraph.Adj 3 5 from by decide).reachable
  apply (SimpleGraph.connected_iff_exists_forall_reachable tenGraph).mpr
  refine ⟨0,?_⟩
  intro v
  fin_cases v
  · exact SimpleGraph.Reachable.rfl
  · exact h0_1
  · exact h0_1.trans h1_2
  · exact h0_1.trans h1_3
  · exact (h0_1.trans h1_2).trans h2_4
  · exact (h0_1.trans h1_3).trans h3_5
  · exact (show tenGraph.Adj 0 6 from by decide).reachable
  · exact (show tenGraph.Adj 0 7 from by decide).reachable
  · exact (show tenGraph.Adj 0 8 from by decide).reachable
  · exact (show tenGraph.Adj 0 9 from by decide).reachable

theorem tenGraph_isTree : tenGraph.IsTree := by
  apply (SimpleGraph.isTree_iff_connected_and_card).mpr
  refine ⟨tenGraph_connected,?_⟩
  rw [← Nat.card_congr tenEdgeEquiv]
  simp

theorem oneGraph_connected : oneGraph.Connected := by
  have h0_1 := (show oneGraph.Adj 0 1 from by decide).reachable
  have h1_2 := (show oneGraph.Adj 1 2 from by decide).reachable
  have h1_3 := (show oneGraph.Adj 1 3 from by decide).reachable
  have h2_4 := (show oneGraph.Adj 2 4 from by decide).reachable
  have h3_5 := (show oneGraph.Adj 3 5 from by decide).reachable
  have h5_10 := (show oneGraph.Adj 5 10 from by decide).reachable
  apply (SimpleGraph.connected_iff_exists_forall_reachable oneGraph).mpr
  refine ⟨0,?_⟩
  intro v
  fin_cases v
  · exact SimpleGraph.Reachable.rfl
  · exact h0_1
  · exact h0_1.trans h1_2
  · exact h0_1.trans h1_3
  · exact (h0_1.trans h1_2).trans h2_4
  · exact (h0_1.trans h1_3).trans h3_5
  · exact (show oneGraph.Adj 0 6 from by decide).reachable
  · exact (show oneGraph.Adj 0 7 from by decide).reachable
  · exact (show oneGraph.Adj 0 8 from by decide).reachable
  · exact (show oneGraph.Adj 0 9 from by decide).reachable
  · exact ((h0_1.trans h1_3).trans h3_5).trans h5_10

theorem oneGraph_isTree : oneGraph.IsTree := by
  apply (SimpleGraph.isTree_iff_connected_and_card).mpr
  refine ⟨oneGraph_connected,?_⟩
  rw [← Nat.card_congr oneEdgeEquiv]
  simp

theorem twoGraph_connected : twoGraph.Connected := by
  have h0_1 := (show twoGraph.Adj 0 1 from by decide).reachable
  have h1_2 := (show twoGraph.Adj 1 2 from by decide).reachable
  have h1_3 := (show twoGraph.Adj 1 3 from by decide).reachable
  have h2_4 := (show twoGraph.Adj 2 4 from by decide).reachable
  have h3_5 := (show twoGraph.Adj 3 5 from by decide).reachable
  have h5_10 := (show twoGraph.Adj 5 10 from by decide).reachable
  have h10_11 := (show twoGraph.Adj 10 11 from by decide).reachable
  apply (SimpleGraph.connected_iff_exists_forall_reachable twoGraph).mpr
  refine ⟨0,?_⟩
  intro v
  fin_cases v
  · exact SimpleGraph.Reachable.rfl
  · exact h0_1
  · exact h0_1.trans h1_2
  · exact h0_1.trans h1_3
  · exact (h0_1.trans h1_2).trans h2_4
  · exact (h0_1.trans h1_3).trans h3_5
  · exact (show twoGraph.Adj 0 6 from by decide).reachable
  · exact (show twoGraph.Adj 0 7 from by decide).reachable
  · exact (show twoGraph.Adj 0 8 from by decide).reachable
  · exact (show twoGraph.Adj 0 9 from by decide).reachable
  · exact ((h0_1.trans h1_3).trans h3_5).trans h5_10
  · exact (((h0_1.trans h1_3).trans h3_5).trans h5_10).trans h10_11

theorem twoGraph_isTree : twoGraph.IsTree := by
  apply (SimpleGraph.isTree_iff_connected_and_card).mpr
  refine ⟨twoGraph_connected,?_⟩
  rw [← Nat.card_congr twoEdgeEquiv]
  simp

end ExactPath.TipGap
