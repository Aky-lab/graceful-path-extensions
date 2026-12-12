import ExactPath.ValleyPatternClassIso
import ExactPath.ValleyPatternClassContraction
import ExactPath.ValleyPatternRefinementWeights

/-! # Actual repeated-quotient source patterns with exact inherited lengths -/
namespace ExactPath.ValleyPattern
open ComponentQuotient
universe u
variable {V : Type u} [Fintype V] (G : SimpleGraph V)
variable (F K : Set (Sym2 V)) (hFK : F ⊆ K) (hK : K ⊆ G.edgeSet) (hT : G.IsTree)
attribute [local instance] Classical.propDecidable
variable [Fintype (Component G K)] [Fintype (Component G F)]
variable [Fintype (Component (quotient G K) (coarseEdges G F K))]
variable (P : LeafSpine (quotient G K)) (hne : (coarseEdges G F K).Nonempty)
variable (keep : ∀ v : P.toSpine.Off,
  s(v.val,P.toSpine.attachment (quotient G K) v) ∈ coarseEdges G F K →
  ∀ y, (quotient G K).Adj (P.toSpine.attachment (quotient G K) v) y →
  s(P.toSpine.attachment (quotient G K) v,y) ∈ coarseEdges G F K)

noncomputable def LeafSpine.refine : LeafSpine (quotient G F) :=
  let R := P.contract (quotient G K) (coarseEdges G F K) (quotient_isTree G K hT hK)
    (coarseEdges_subset G F K hFK hT.isAcyclic hK) hne keep
  R.mapIso _ _ (refinementQuotientIso G F K hFK hK hT)

 theorem LeafSpine.refine_admissible (weight : Sym2 V → ℝ)
    (ha : P.Admissible (quotient G K) (quotient_isTree G K hT hK)
      (quotientRawWeight G K hT.isAcyclic hK weight)) :
    (P.refine G F K hFK hK hT hne keep).Admissible (quotient G F)
      (quotient_isTree G F hT (hFK.trans hK))
      (quotientRawWeight G F hT.isAcyclic (hFK.trans hK) weight) := by
  apply LeafSpine.mapIso_admissible
    (quotient (quotient G K) (coarseEdges G F K)) (quotient G F)
    (P.contract (quotient G K) (coarseEdges G F K) (quotient_isTree G K hT hK)
      (coarseEdges_subset G F K hFK hT.isAcyclic hK) hne keep)
    (refinementQuotientIso G F K hFK hK hT)
    (quotient_isTree _ _ (quotient_isTree G K hT hK)
      (coarseEdges_subset G F K hFK hT.isAcyclic hK))
  · intro x y hxy
    exact (refinement_rawWeight G F K hFK hK hT weight hxy).symm
  · exact P.contract_admissible _ _ _ _ hne keep _ ha

end ExactPath.ValleyPattern
