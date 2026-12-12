import ExactPath.OrderedPatternMargins

/-! # Exact margin transport through the proved pattern isomorphisms -/
namespace ExactPath.OrderedPattern.Data
open ComponentQuotient
open scoped BigOperators
attribute [local instance] Classical.propDecidable
universe u v
variable {V : Type u} {W : Type v} {G : SimpleGraph V} {H : SimpleGraph W}
  (D : ExactPath.OrderedPattern.Data G) (A : H ≃g G)

 theorem pullback_ancestor_iff (e f : H.edgeSet) :
    ExactPath.OrderedPattern.StrictAncestor H (D.pullback A).root e.val f.val ↔
      ExactPath.OrderedPattern.StrictAncestor G D.root
        (A.mapEdgeSet e).val (A.mapEdgeSet f).val := by
  have hi := ExactPath.OrderedPattern.iso_strictAncestor_iff A (A.symm D.root) e.val f.val
  rw [A.apply_symm_apply] at hi
  exact hi.symm

 theorem pullback_earlier_image [Fintype G.edgeSet] [Fintype H.edgeSet] (e : H.edgeSet) :
    ((D.pullback A).earlier e).image A.mapEdgeSet = D.earlier (A.mapEdgeSet e) := by
  classical
  ext f
  constructor
  · intro hf
    obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp hf
    obtain ⟨_,hs,hr,hn⟩ := Finset.mem_filter.mp ha
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,hs,hr,
      (not_congr (D.pullback_ancestor_iff A a e)).mp hn⟩
  · intro hf
    obtain ⟨_,hs,hr,hn⟩ := Finset.mem_filter.mp hf
    refine Finset.mem_image.mpr ⟨A.mapEdgeSet.symm f,Finset.mem_filter.mpr
      ⟨Finset.mem_univ _,?_,?_,?_⟩,A.mapEdgeSet.apply_symm_apply f⟩
    · change D.side (A.mapEdgeSet (A.mapEdgeSet.symm f)) = _
      simpa only [Equiv.apply_symm_apply] using hs
    · change D.rank (A.mapEdgeSet (A.mapEdgeSet.symm f)) < _
      simpa only [Equiv.apply_symm_apply] using hr
    · apply (not_congr (D.pullback_ancestor_iff A (A.mapEdgeSet.symm f) e)).mpr
      simpa only [Equiv.apply_symm_apply] using hn

 theorem pullback_relativeMargin [Fintype G.edgeSet] [Fintype H.edgeSet]
    (eta : ℝ) (L : G.edgeSet → ℝ) (hmargin : D.RelativeMargin eta L) :
    (D.pullback A).RelativeMargin eta (fun e => L (A.mapEdgeSet e)) := by
  classical
  intro e
  have hi := hmargin (A.mapEdgeSet e)
  rw [← D.pullback_earlier_image A e,Finset.sum_image
    (fun a _ b _ h => A.mapEdgeSet.injective h)] at hi
  exact hi

end ExactPath.OrderedPattern.Data
