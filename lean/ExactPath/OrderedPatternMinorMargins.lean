import ExactPath.OrderedAsymptoticExtraction

/-! # Exact ordered lengths of the actual minor-pattern quotient -/
namespace ExactPath.OrderedPattern
open ComponentQuotient ComponentSubdivision ComponentMinorPattern
open scoped BigOperators
universe u
variable {V : Type u} [Fintype V] (G : SimpleGraph V) [Fintype G.edgeSet]
  (F K : Set (Sym2 V)) (hFK : F ⊆ K) (hG : G.IsTree) (hK : K ⊆ G.edgeSet)
  (c : Component G F)

noncomputable def minorGraphIso :
    quotient (componentGraph G F c) (minorSites G F K c) ≃g
      componentGraph (quotient G K) (coarseEdges G F K)
        ((refinementComponentEquiv G F K hFK hG.isAcyclic hK).symm c) :=
  (localQuotientIso G F K hFK hG hK c).trans
    (coarseGroupIso G F K hFK hG.isAcyclic hK c).symm

/-- The local-to-fine pattern map sends each designated edge to exactly its
original selected fine edge, preserving its original host endpoints. -/
theorem minor_pattern_original_edge (e : minorSites G F K c) :
    Data.componentEdge (coarseEdges G F K)
      ((refinementComponentEquiv G F K hFK hG.isAcyclic hK).symm c)
      ((minorGraphIso G F K hFK hG hK c).mapEdgeSet
        (selectedEdgeEquiv (componentGraph G F c) (minorSites G F K c)
          (componentGraph_isTree G F hG.isAcyclic c).isAcyclic (minorSites_subset G F K hK c) e)) =
    selectedEdgeEquiv G K hG.isAcyclic hK ⟨e.val.map Subtype.val,e.property⟩ := by
  apply Subtype.ext
  change (((e.val.map (componentOf (componentGraph G F c) (minorSites G F K c))).map
    (minorGraphIso G F K hFK hG hK c)).map Subtype.val) =
    (e.val.map Subtype.val).map (componentOf G K)
  simp only [Sym2.map_map]
  congr 1

variable [Fintype (quotient G K).edgeSet] (D : Data (quotient G K))

/-- A minor seed reads the unmodified lengths of its original selected edges.
All heredity comes from actual component ancestry and graph maps. -/
theorem minor_relativeMargin [Fintype (quotient (componentGraph G F c) (minorSites G F K c)).edgeSet]
    (eta : ℝ) (heta : 0≤1+eta) (L : G.edgeSet → ℝ) (hL : ∀e,0≤L e)
    (hm : D.RelativeMargin eta (patternValue G hG K hK L)) :
    (D.minor G F K hFK hG hK c).RelativeMargin eta
      (patternValue (componentGraph G F c) (componentGraph_isTree G F hG.isAcyclic c)
        (minorSites G F K c) (minorSites_subset G F K hK c) (fun e => L (seedEdge G F c e))) := by
  classical
  letI : Fintype (componentGraph (quotient G K) (coarseEdges G F K)
    ((refinementComponentEquiv G F K hFK hG.isAcyclic hK).symm c)).edgeSet := Fintype.ofFinite _
  have hc := D.component_relativeMargin (coarseEdges G F K)
    ((refinementComponentEquiv G F K hFK hG.isAcyclic hK).symm c)
    (quotient_isTree G K hG hK) eta heta (patternValue G hG K hK L) (fun e => hL _) hm
  have ht := (D.component (coarseEdges G F K)
    ((refinementComponentEquiv G F K hFK hG.isAcyclic hK).symm c)
    (quotient_isTree G K hG hK)).pullback_relativeMargin
      (minorGraphIso G F K hFK hG hK c) eta _ hc
  have heq : (fun e => patternValue G hG K hK L
    (Data.componentEdge (coarseEdges G F K)
      ((refinementComponentEquiv G F K hFK hG.isAcyclic hK).symm c)
      ((minorGraphIso G F K hFK hG hK c).mapEdgeSet e))) =
    patternValue (componentGraph G F c) (componentGraph_isTree G F hG.isAcyclic c)
      (minorSites G F K c) (minorSites_subset G F K hK c) (fun e => L (seedEdge G F c e)) := by
    funext e
    obtain ⟨a,rfl⟩ := (selectedEdgeEquiv (componentGraph G F c) (minorSites G F K c)
      (componentGraph_isTree G F hG.isAcyclic c).isAcyclic (minorSites_subset G F K hK c)).surjective e
    rw [minor_pattern_original_edge G F K hFK hG hK c]
    simp only [patternValue,Data.retainedEdge,Equiv.symm_apply_apply]
    rfl
  rw [heq] at ht
  exact ht

end ExactPath.OrderedPattern
