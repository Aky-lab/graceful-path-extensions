import ExactPath.FourLeafPatternExtraction
import ExactPath.ComponentQuotientRefinementIso

/-! # The actual major tree and inherited four-leaf bound -/
namespace ExactPath.FourLeafPattern
open ComponentSubdivision ComponentQuotient ComponentAbsorption TreeBranchPattern
universe u
variable {V : Type u} [Fintype V] (G : SimpleGraph V) [Fintype G.edgeSet]
  (S : Set G.edgeSet) (hG : G.IsTree) (D : NormalizedBad G S)

/-- The major tree is a computed cut-component quotient of the supplied host. -/
abbrev majorTree := quotient G D.majorCut

include hG in
 theorem majorTree_isTree : (majorTree G S D).IsTree :=
  quotient_isTree G D.majorCut hG D.majorCut_subset_edges

include hG in
/-- Contracting minor edges of the designated pattern produces the actual
major tree, so its degree-one leaf count cannot increase. -/
theorem majorTree_leaves_le : Nat.card (Leaves (majorTree G S D))≤
    Nat.card (Leaves (quotient G (originalCut G S))) := by
  have he := Nat.card_congr (isoLeaves _
    (refinementQuotientIso G D.majorCut (originalCut G S) D.majorCut_subset_sites
      (originalCut_subset G S) hG))
  rw [← he]
  exact quotient_card_leaves_le (quotient G (originalCut G S))
    (coarseEdges G D.majorCut (originalCut G S))
    (quotient_isTree G (originalCut G S) hG (originalCut_subset G S))
    (coarseEdges_subset G D.majorCut (originalCut G S) D.majorCut_subset_sites
      hG.isAcyclic (originalCut_subset G S))

include hG in
 theorem majorTree_four_leaves
    (hpattern : Nat.card (Leaves (quotient G (originalCut G S)))≤4) :
    Nat.card (Leaves (majorTree G S D))≤4 :=
  (majorTree_leaves_le G S hG D).trans hpattern

include hG in
/-- Nonempty original major sites provide an actual adjacent pair in the
major tree; no distinguished edge is supplied from outside the construction. -/
theorem majorTree_has_edge : ∃ r s,(majorTree G S D).Adj r s := by
  obtain ⟨e,he⟩ := D.majorCut_nonempty
  induction e using Sym2.inductionOn with
  | _ x y => exact ⟨componentOf G D.majorCut x,componentOf G D.majorCut y,
      quotient_adj_of_selected G D.majorCut hG.isAcyclic D.majorCut_subset_edges he⟩

end ExactPath.FourLeafPattern
