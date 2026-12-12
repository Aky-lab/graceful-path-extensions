import ExactPath.OneEdgeSubdivisionTheorem
import ExactPath.EdgeSubdivisionGraph

/-! The fixed-edge subdivision foundation, with no supplied existence theorem. -/
namespace ExactPath
universe u

/-- Replacing any prescribed edge of any finite tree by every sufficiently
longer path gives an alpha graph. The parameter counts new internal vertices,
and the conclusion has no parity restriction. -/
theorem alpha_subdivideEdge_eventually {V : Type u} [Finite V]
    (G : SimpleGraph V) (r w : V) (hG : G.IsTree) (hrw : G.Adj r w) :
    ∃ K, ∀ k, K≤k → Alpha (subdivideEdge G r w k) := by
  obtain ⟨K,hK⟩ := alpha_connector_eventually
    (edgeLeft G r w).toSimpleGraph (edgeRight G r w).toSimpleGraph
    (edgeLeftRoot G r w) (edgeRightRoot G r w)
    (edgeLeft_isTree G r w hG) (edgeRight_isTree G r w hG)
  refine ⟨K,?_⟩
  intro k hk
  exact (alpha_iso_iff (edgeSubdivisionIso G r w hG hrw k)).mp (hK k hk)

/-- In particular, every sufficiently large subdivision count is graceful. -/
theorem graceful_subdivideEdge_eventually {V : Type u} [Finite V]
    (G : SimpleGraph V) (r w : V) (hG : G.IsTree) (hrw : G.Adj r w) :
    ∃ K, ∀ k, K≤k → Graceful (subdivideEdge G r w k) := by
  obtain ⟨K,hK⟩ := alpha_subdivideEdge_eventually G r w hG hrw
  exact ⟨K,fun k hk => (hK k hk).graceful⟩

end ExactPath
