import ExactPath.ValleyPatternAdmissibility

/-! # Exact survivor lengths through actual bounded-site absorption -/
namespace ExactPath.ValleyPattern
open ComponentQuotient ComponentSubdivision ComponentAbsorption
universe u
variable {V : Type u} [Fintype V] (G : SimpleGraph V) (O : Orientation G)
  (b n : G.edgeSet → ℕ) (hG : G.IsTree) (M : Set G.edgeSet)
  (hb : ∀ e ∈ M,b e=0)

 theorem absorbed_physicalWeight (e : M) :
    physicalWeight (Host G O b) (freshCount G O b n hG)
      (liftedCutEquiv G O b hG M hb e).val = physicalWeight G n e.val.val := by
  rw [show (liftedCutEquiv G O b hG M hb e).val =
    (⟨(liftedCutEquiv G O b hG M hb e).val,
      liftedCut_subset G O b hG M (liftedCutEquiv G O b hG M hb e).property⟩ :
      (Host G O b).edgeSet).val from rfl, physicalWeight_edge,physicalWeight_edge]
  unfold freshCount
  rw [liftedCutEquiv_origin]

/-- Every selected quotient edge retains its exact physical replacement
length through the derived collapse isomorphism. -/
theorem absorbed_quotientWeight (e : (quotient (Host G O b)
      (liftedCut G O b hG M)).edgeSet) :
    quotientWeight (Host G O b) (liftedCut G O b hG M)
      (ComponentSubdivision.isTree G O b hG).isAcyclic (liftedCut_subset G O b hG M)
      (physicalWeight (Host G O b) (freshCount G O b n hG)) e =
    quotientWeight G (originalCut G M) hG.isAcyclic (originalCut_subset G M)
      (physicalWeight G n) ((collapseQuotientIso G O b hG M hb).mapEdgeSet e) := by
  classical
  obtain ⟨f,rfl⟩ := (selectedEdgeEquiv (Host G O b) (liftedCut G O b hG M)
    (ComponentSubdivision.isTree G O b hG).isAcyclic (liftedCut_subset G O b hG M)).surjective e
  obtain ⟨a,rfl⟩ := (liftedCutEquiv G O b hG M hb).surjective f
  rw [collapseQuotientIso_edge,quotientWeight_selected,quotientWeight_selected]
  exact absorbed_physicalWeight G O b n hG M hb a

/-- Endpoint form used by local arm guards and canonical arm lists. -/
theorem absorbed_rawWeight {x y : Component (Host G O b) (liftedCut G O b hG M)}
    (hxy : (quotient (Host G O b) (liftedCut G O b hG M)).Adj x y) :
    quotientRawWeight (Host G O b) (liftedCut G O b hG M)
      (ComponentSubdivision.isTree G O b hG).isAcyclic (liftedCut_subset G O b hG M)
      (physicalWeight (Host G O b) (freshCount G O b n hG)) s(x,y) =
    quotientRawWeight G (originalCut G M) hG.isAcyclic (originalCut_subset G M)
      (physicalWeight G n) s(collapseQuotientIso G O b hG M hb x,
        collapseQuotientIso G O b hG M hb y) := by
  classical
  have ht := (collapseQuotientIso G O b hG M hb).map_rel_iff.mpr hxy
  change s(x,y) ∈ (quotient (Host G O b) (liftedCut G O b hG M)).edgeSet at hxy
  change s(collapseQuotientIso G O b hG M hb x,collapseQuotientIso G O b hG M hb y) ∈ (quotient G (originalCut G M)).edgeSet at ht
  simp only [quotientRawWeight,dif_pos hxy,dif_pos ht]
  exact absorbed_quotientWeight G O b n hG M hb ⟨s(x,y),hxy⟩

end ExactPath.ValleyPattern
