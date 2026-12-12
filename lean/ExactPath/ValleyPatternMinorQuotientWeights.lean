import ExactPath.ValleyPatternWeights
import ExactPath.ComponentMinorPatternLeaves

/-! # Actual source weights on each induced minor pattern quotient -/
namespace ExactPath.ValleyPattern
open ComponentQuotient ComponentSubdivision ComponentMinorPattern
universe u
variable {V : Type u} [Fintype V] (G : SimpleGraph V) (F K : Set (Sym2 V))
  (hFK : F ⊆ K) (hK : K ⊆ G.edgeSet) (hT : G.IsTree) (c : Component G F)
attribute [local instance] Classical.propDecidable

 theorem minor_quotient_rawWeight (weight : Sym2 V → ℝ)
    {x y : Component (componentGraph G F c) (minorSites G F K c)}
    (hxy : (quotient (componentGraph G F c) (minorSites G F K c)).Adj x y) :
    quotientRawWeight (componentGraph G F c) (minorSites G F K c)
      (componentGraph_isTree G F hT.isAcyclic c).isAcyclic (minorSites_subset G F K hK c)
      (fun e => weight (e.map Subtype.val)) s(x,y) =
    quotientRawWeight G K hT.isAcyclic hK weight
      s((localQuotientIso G F K hFK hT hK c x).val,
        (localQuotientIso G F K hFK hT hK c y).val) := by
  obtain ⟨a,b,hab,he,rfl,rfl⟩ :=
    (quotient_adj_iff_exists_original (componentGraph G F c) (minorSites G F K c)
      (componentGraph_isTree G F hT.isAcyclic c).isAcyclic (minorSites_subset G F K hK c) x y).mp hxy
  rw [quotientRawWeight_selected _ _ _ _ _ he]
  change weight s(a.val,b.val) = quotientRawWeight G K hT.isAcyclic hK weight
    s(componentOf G K a.val,componentOf G K b.val)
  exact (quotientRawWeight_selected G K hT.isAcyclic hK weight he).symm

end ExactPath.ValleyPattern
