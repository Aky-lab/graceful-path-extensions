import ExactPath.ComponentMinorPatternEdges

/-! # A minor seed's designated pattern is an actual induced quotient subtree -/
namespace ExactPath.ComponentMinorPattern
open ComponentSubdivision ComponentQuotient
universe u
variable {V : Type u} [Finite V] (G : SimpleGraph V) (F K : Set (Sym2 V))
  (hFK : F ⊆ K) (hG : G.IsTree) (hK : K ⊆ G.edgeSet) (c : Component G F)

include hG hK in
 theorem componentMap_bijective : Function.Bijective (componentMap G F K hFK c) := by
  apply (componentMap_surjective G F K hFK c).bijective_of_nat_card_le
  have hc := card_components (componentGraph G F c) (minorSites G F K c)
    (componentGraph_isTree G F hG.isAcyclic c) (minorSites_subset G F K hK c)
  have hg := (SimpleGraph.isTree_iff_connected_and_card.mp
    (coarseGroupGraph_isTree G F K hFK hG hK c)).2
  have he := Nat.card_congr (edgeEquiv G F K hFK hG.isAcyclic hK c)
  omega

noncomputable def componentEquiv : Component (componentGraph G F c) (minorSites G F K c) ≃
    CoarseFiber G F K hFK c :=
  Equiv.ofBijective _ (componentMap_bijective G F K hFK hG hK c)

@[simp] theorem componentEquiv_mk (v : Fiber G F c) :
    componentEquiv G F K hFK hG hK c
      (componentOf (componentGraph G F c) (minorSites G F K c) v)=
        fineVertex G F K hFK c v := rfl

 theorem componentEdge_commute (e : Sym2 (Fiber G F c)) :
    (e.map (componentOf (componentGraph G F c) (minorSites G F K c))).map
      (componentEquiv G F K hFK hG hK c)=e.map (fineVertex G F K hFK c) := by
  induction e using Sym2.inductionOn with
  | _ x y => rfl

/-- The actual designated-edge quotient of each component seed is precisely
the fine original quotient induced on the fine components in that seed. -/
noncomputable def localQuotientIso :
    quotient (componentGraph G F c) (minorSites G F K c) ≃g coarseGroupGraph G F K hFK c where
  toEquiv := componentEquiv G F K hFK hG hK c
  map_rel_iff' := by
    intro a b
    change s(componentEquiv G F K hFK hG hK c a,componentEquiv G F K hFK hG hK c b) ∈
      (coarseGroupGraph G F K hFK c).edgeSet ↔
      s(a,b) ∈ (quotient (componentGraph G F c) (minorSites G F K c)).edgeSet
    rw [quotient_edgeSet (componentGraph G F c) (minorSites G F K c)
      (componentGraph_isTree G F hG.isAcyclic c).isAcyclic (minorSites_subset G F K hK c)]
    constructor
    · intro h
      obtain ⟨e,he⟩ := edgeMap_surjective G F K hFK hG.isAcyclic hK c
        ⟨s(componentEquiv G F K hFK hG hK c a,componentEquiv G F K hFK hG hK c b),h⟩
      refine ⟨e.val,e.property,?_⟩
      apply Sym2.map.injective (componentEquiv G F K hFK hG hK c).injective
      rw [componentEdge_commute]
      exact congrArg Subtype.val he
    · rintro ⟨e,he,heq⟩
      have ht : (edgeMap G F K hFK hG.isAcyclic hK c ⟨e,he⟩).val=
          s(componentEquiv G F K hFK hG hK c a,componentEquiv G F K hFK hG hK c b) := by
        change e.map (fineVertex G F K hFK c)=_
        rw [← componentEdge_commute G F K hFK hG hK c e,heq]
        rfl
      rw [← ht]
      exact (edgeMap G F K hFK hG.isAcyclic hK c ⟨e,he⟩).property

@[simp] theorem localQuotientIso_original (v : Fiber G F c) :
    (localQuotientIso G F K hFK hG hK c
      (componentOf (componentGraph G F c) (minorSites G F K c) v)).val=
        componentOf G K v.val := rfl

/-- Local selected-edge identities are retained by the pattern isomorphism. -/
theorem localQuotientIso_selected_edge (e : minorSites G F K c) :
    (localQuotientIso G F K hFK hG hK c).mapEdgeSet
      (selectedEdgeEquiv (componentGraph G F c) (minorSites G F K c)
        (componentGraph_isTree G F hG.isAcyclic c).isAcyclic (minorSites_subset G F K hK c) e)=
      edgeEquiv G F K hFK hG.isAcyclic hK c e := by
  apply Subtype.ext
  exact componentEdge_commute G F K hFK hG hK c e.val

end ExactPath.ComponentMinorPattern
