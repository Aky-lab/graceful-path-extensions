import ExactPath.ValleyPatternClassMinor
import ExactPath.ValleyPatternClassIso
import ExactPath.ValleyPatternMinorQuotientWeights

/-! # Uniform actual source-pattern inheritance for every nontrivial seed -/
namespace ExactPath.ValleyPattern
open ComponentQuotient ComponentSubdivision ComponentMinorPattern
universe u
variable {V : Type u} [Fintype V] (G : SimpleGraph V) (F K : Set (Sym2 V))
  (hFK : F ⊆ K) (hK : K ⊆ G.edgeSet) (hT : G.IsTree) (c : Component G F)
attribute [local instance] Classical.propDecidable

noncomputable def minorPatternIso :
    quotient (componentGraph G F c) (minorSites G F K c) ≃g
      componentGraph (quotient G K) (coarseEdges G F K)
        ((refinementComponentEquiv G F K hFK hT.isAcyclic hK).symm c) :=
  (localQuotientIso G F K hFK hT hK c).trans
    (coarseGroupIso G F K hFK hT.isAcyclic hK c).symm

include hFK in
 theorem exists_minor_quotient_pattern (P : LeafSpine (quotient G K))
    (hne : (minorSites G F K c).Nonempty) :
    ∃ R : LeafSpine (quotient (componentGraph G F c) (minorSites G F K c)),
      ∀ weight : Sym2 V → ℝ,
      P.Admissible (quotient G K) (quotient_isTree G K hT hK)
        (quotientRawWeight G K hT.isAcyclic hK weight) →
      R.Admissible (quotient (componentGraph G F c) (minorSites G F K c))
        (quotient_isTree _ _ (componentGraph_isTree G F hT.isAcyclic c) (minorSites_subset G F K hK c))
        (quotientRawWeight (componentGraph G F c) (minorSites G F K c)
          (componentGraph_isTree G F hT.isAcyclic c).isAcyclic (minorSites_subset G F K hK c)
          (fun e => weight (e.map Subtype.val))) := by
  let J := minorPatternIso G F K hFK hK hT c
  have he : ∃ a b, (quotient (componentGraph G F c) (minorSites G F K c)).Adj a b := by
    obtain ⟨e,he⟩ := hne
    induction e using Sym2.inductionOn with
    | _ a b => exact ⟨_,_,quotient_adj_of_selected _ _
        (componentGraph_isTree G F hT.isAcyclic c).isAcyclic (minorSites_subset G F K hK c) he⟩
  obtain ⟨a,b,hab⟩ := he
  obtain ⟨Q,hQ⟩ := P.exists_minor (quotient G K) (coarseEdges G F K)
    ((refinementComponentEquiv G F K hFK hT.isAcyclic hK).symm c)
    (quotient_isTree G K hT hK) ⟨J a,J b,J.map_rel_iff.mpr hab⟩
  refine ⟨Q.mapIso _ _ J.symm,?_⟩
  intro weight ha
  apply Q.mapIso_admissible _ _ J.symm
    (source := fun e => quotientRawWeight G K hT.isAcyclic hK weight (e.map Subtype.val))
    (componentGraph_isTree _ _ (quotient_isTree G K hT hK).isAcyclic _)
  · intro x y hxy
    have hs := J.symm.map_rel_iff.mpr hxy
    have hh := minor_quotient_rawWeight G F K hFK hK hT c weight hs
    change _ = quotientRawWeight G K hT.isAcyclic hK weight s((J (J.symm x)).val,(J (J.symm y)).val) at hh
    simpa only [RelIso.apply_symm_apply] using hh
  · exact hQ _ ha

end ExactPath.ValleyPattern
