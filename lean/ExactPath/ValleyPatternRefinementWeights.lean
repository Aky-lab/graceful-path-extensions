import ExactPath.ValleyPatternWeights
import ExactPath.ComponentQuotientRefinementIso

/-! # Exact length transport through actual quotient composition -/
namespace ExactPath.ValleyPattern
open ComponentQuotient
universe u
variable {V : Type u} [Fintype V] (G : SimpleGraph V) (F K : Set (Sym2 V))
  (hFK : F ⊆ K) (hK : K ⊆ G.edgeSet) (hT : G.IsTree)
attribute [local instance] Classical.propDecidable

 theorem refinement_quotientWeight (weight : Sym2 V → ℝ)
    (e : (quotient (quotient G K) (coarseEdges G F K)).edgeSet) :
    quotientWeight (quotient G K) (coarseEdges G F K)
      (quotient_isTree G K hT hK).isAcyclic (coarseEdges_subset G F K hFK hT.isAcyclic hK)
      (quotientRawWeight G K hT.isAcyclic hK weight) e =
    quotientWeight G F hT.isAcyclic (hFK.trans hK) weight
      ((refinementQuotientIso G F K hFK hK hT).mapEdgeSet e) := by
  obtain ⟨f,rfl⟩ := (selectedEdgeEquiv (quotient G K) (coarseEdges G F K)
    (quotient_isTree G K hT hK).isAcyclic (coarseEdges_subset G F K hFK hT.isAcyclic hK)).surjective e
  obtain ⟨a,rfl⟩ := (coarseEdgesEquiv G F K hFK hT.isAcyclic hK).surjective f
  rw [refinementQuotientIso_selected_edge,quotientWeight_selected,quotientWeight_selected]
  obtain ⟨a,ha⟩ := a
  induction a using Sym2.inductionOn with
  | _ x y => exact quotientRawWeight_selected G K hT.isAcyclic hK weight (hFK ha)

 theorem refinement_rawWeight (weight : Sym2 V → ℝ)
    {x y : Component (quotient G K) (coarseEdges G F K)}
    (hxy : (quotient (quotient G K) (coarseEdges G F K)).Adj x y) :
    quotientRawWeight (quotient G K) (coarseEdges G F K)
      (quotient_isTree G K hT hK).isAcyclic (coarseEdges_subset G F K hFK hT.isAcyclic hK)
      (quotientRawWeight G K hT.isAcyclic hK weight) s(x,y) =
    quotientRawWeight G F hT.isAcyclic (hFK.trans hK) weight
      s(refinementQuotientIso G F K hFK hK hT x,refinementQuotientIso G F K hFK hK hT y) := by
  have ht := (refinementQuotientIso G F K hFK hK hT).map_rel_iff.mpr hxy
  change s(x,y) ∈ (quotient (quotient G K) (coarseEdges G F K)).edgeSet at hxy
  change s(refinementQuotientIso G F K hFK hK hT x,refinementQuotientIso G F K hFK hK hT y) ∈ (quotient G F).edgeSet at ht
  simp only [quotientRawWeight,dif_pos hxy,dif_pos ht]
  exact refinement_quotientWeight G F K hFK hK hT weight ⟨s(x,y),hxy⟩

end ExactPath.ValleyPattern
