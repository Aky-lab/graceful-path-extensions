import ExactPath.OrderedPatternMarginTransport

/-! # Coarsened margins retain the exact original surviving edge lengths -/
namespace ExactPath.OrderedPattern.Data
open ComponentQuotient
universe u
variable {V : Type u} [Finite V] (G : SimpleGraph V) (F K : Set (Sym2 V))
  (hFK : F ⊆ K) (hG : G.IsTree) (hK : K ⊆ G.edgeSet)

/-- The two-step contraction/quotient isomorphism remembers precisely the
original fine-pattern edge, not merely its numeric order or length. -/
theorem coarsen_original_edge (e : F) :
    retainedEdge (coarseEdges G F K) (quotient_isTree G K hG hK).isAcyclic
      (coarseEdges_subset G F K hFK hG.isAcyclic hK)
      ((refinementQuotientIso G F K hFK hK hG).symm.mapEdgeSet
        (selectedEdgeEquiv G F hG.isAcyclic (hFK.trans hK) e)) =
    selectedEdgeEquiv G K hG.isAcyclic hK ⟨e.val,hFK e.property⟩ := by
  have he := refinementQuotientIso_selected_edge G F K hFK hK hG e
  have hinv := congrArg (refinementQuotientIso G F K hFK hK hG).symm.mapEdgeSet he
  have hh : (refinementQuotientIso G F K hFK hK hG).symm.mapEdgeSet
      (selectedEdgeEquiv G F hG.isAcyclic (hFK.trans hK) e) =
      selectedEdgeEquiv (quotient G K) (coarseEdges G F K)
        (quotient_isTree G K hG hK).isAcyclic
        (coarseEdges_subset G F K hFK hG.isAcyclic hK)
        (coarseEdgesEquiv G F K hFK hG.isAcyclic hK e) := by
    exact hinv.symm.trans ((refinementQuotientIso G F K hFK hK hG).mapEdgeSet.symm_apply_apply _)
  rw [hh]
  apply Subtype.ext
  simp only [retainedEdge,Equiv.symm_apply_apply,coarseEdgesEquiv_val,selectedEdgeEquiv_val]

/-- The coarser-pattern length vector is obtained by the exact original edge
inclusion into the fine pattern. -/
noncomputable def coarsenedLength (L : (quotient G K).edgeSet → ℝ)
    (e : (quotient G F).edgeSet) : ℝ :=
  L (selectedEdgeEquiv G K hG.isAcyclic hK
    ⟨((selectedEdgeEquiv G F hG.isAcyclic (hFK.trans hK)).symm e).val,
      hFK ((selectedEdgeEquiv G F hG.isAcyclic (hFK.trans hK)).symm e).property⟩)

 theorem coarsen_relativeMargin [Fintype (quotient G K).edgeSet]
    [Fintype (quotient G F).edgeSet]
    [Fintype (quotient (quotient G K) (coarseEdges G F K)).edgeSet]
    (D : ExactPath.OrderedPattern.Data (quotient G K))
    (eta : ℝ) (heta : 0≤1+eta) (L : (quotient G K).edgeSet → ℝ)
    (hL : ∀e,0≤L e) (hm : D.RelativeMargin eta L) :
    (D.coarsen G F K hFK hG hK).RelativeMargin eta (coarsenedLength G F K hFK hG hK L) := by
  have hc := D.contract_relativeMargin (coarseEdges G F K)
    (quotient_isTree G K hG hK).isAcyclic (coarseEdges_subset G F K hFK hG.isAcyclic hK)
    eta heta L hL hm
  have ht := (D.contract (coarseEdges G F K) (quotient_isTree G K hG hK).isAcyclic
    (coarseEdges_subset G F K hFK hG.isAcyclic hK)).pullback_relativeMargin
      (refinementQuotientIso G F K hFK hK hG).symm eta _ hc
  have heq : (fun e => L (retainedEdge (coarseEdges G F K)
      (quotient_isTree G K hG hK).isAcyclic (coarseEdges_subset G F K hFK hG.isAcyclic hK)
      ((refinementQuotientIso G F K hFK hK hG).symm.mapEdgeSet e))) =
      coarsenedLength G F K hFK hG hK L := by
    funext e
    obtain ⟨a,rfl⟩ := (selectedEdgeEquiv G F hG.isAcyclic (hFK.trans hK)).surjective e
    rw [coarsen_original_edge G F K hFK hG hK a]
    simp only [coarsenedLength,Equiv.symm_apply_apply]
  rw [heq] at ht
  exact ht

end ExactPath.OrderedPattern.Data
