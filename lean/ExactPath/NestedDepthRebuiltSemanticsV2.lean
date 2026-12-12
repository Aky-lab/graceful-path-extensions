import ExactPath.NestedDepthSearchGraph
import ExactPath.NestedDepthHistoryRecursion
import ExactPath.NestedDepthRebuiltInventory

/-! Reconstructed semantic wrappers. These contain no numerical census premise
and do not identify named vectors up to graph isomorphism or rank reflection. -/
namespace ExactPath.NestedDepth.Reconstructed
open ExactPath.NestedDepth ExactPath.FiniteReport

/-- Maximum over actual inherited-order leaf deletions of this rank inventory. -/
def ActualMaximum (es : DepthOrder) (k : Nat) : Prop :=
  ActualHistory 11 es k ∧ ∀ j, ActualHistory 11 es j → j ≤ k

theorem actual_maximum_of_checked {es : DepthOrder} {k : Nat}
    (hb : IntervalExperiment.Bounded 12 es) (hn : es.Nodup)
    (hl : es.length = 11) (hd : deletionDepth es = k) : ActualMaximum es k := by
  simpa only [ActualMaximum, hd] using
    (deletionDepth_actual_max hb hn hl (by decide : 11 ≤ 34))

theorem inventoryOK_sound {r : List Nat} (h : inventoryOK r = true) :
    IntervalExperiment.Bounded 12 (canonicalRankEdges nestedWitnessTree r) ∧
    (canonicalRankEdges nestedWitnessTree r).Nodup ∧
    (canonicalRankEdges nestedWitnessTree r).length = 11 := by
  simp only [inventoryOK, Bool.and_eq_true_iff, decide_eq_true_eq] at h
  refine ⟨?_, h.1.2, h.1.1⟩
  intro e he
  exact of_decide_eq_true (List.all_eq_true.mp h.2 e he)

/-- An actual source labeling is represented by its twelve named vertex ranks.
This uses the independently proved search completeness, not a histogram. -/
theorem source_labeling_in_search
    (f : GracefulLabeling (sourceGraph 12 nestedWitnessTree) 11) :
    (List.range 12).map (sourceRanks f) ∈ search 12 11 ⟨nestedWitnessTree, []⟩ := by
  apply source_labeling_occurs
  unfold InBounds
  decide +kernel

end ExactPath.NestedDepth.Reconstructed
