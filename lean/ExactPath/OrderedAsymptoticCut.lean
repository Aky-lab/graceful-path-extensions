import ExactPath.OrderedAsymptoticStubs
import ExactPath.ComponentCutEncoding
import ExactPath.FourLeafPatternMajorAllocation

/-! # The actual major cut at the inherited ordered root -/
namespace ExactPath.OrderedPattern
open ComponentQuotient ComponentSubdivision ComponentAbsorption
open scoped BigOperators
variable {V : Type} [Fintype V] (G : SimpleGraph V) [Fintype G.edgeSet]
  (S : Set G.edgeSet) (hG : G.IsTree)
  [Fintype (quotient G (originalCut G S)).edgeSet]
  (D : Data (quotient G (originalCut G S))) (N : FourLeafPattern.NormalizedBad G S)
  (E : RootedEdgeEncoding (quotient G N.majorCut) (majorData G S hG D N).root)

/-- Ports and major original-edge names are derived for the exact inherited
root, so the finite ordered quotient and sparse allocation use one encoding. -/
noncomputable abbrev orderedCut : Cut G N.majorCut :=
  Cut.ofEncoding G N.majorCut hG.isAcyclic N.majorCut_subset_edges (majorData G S hG D N).root E

 theorem orderedCut_majorLimit (e : (orderedCut G S hG D N E).Major) :
    FourLeafPattern.majorLimit G S N (orderedCut G S hG D N E) e =
    patternValue G hG N.majorCut N.majorCut_subset_edges N.limit (E.edge e) := rfl

 theorem orderedCut_majorCount (t : ℕ) (e : (orderedCut G S hG D N E).Major) :
    FourLeafPattern.majorCount G S N (orderedCut G S hG D N E) t e =
    N.counts t (Data.retainedEdge N.majorCut hG.isAcyclic N.majorCut_subset_edges (E.edge e)) := rfl

/-- The major cut is nonempty, hence its rooted edge type is nonempty at the
inherited root, independently of all approximation counts and labels. -/
theorem orderedCut_major_nonempty : Nonempty (orderedCut G S hG D N E).Major := by
  obtain ⟨e,he⟩ := N.majorCut_nonempty
  exact ⟨(orderedCut G S hG D N E).majorEquiv.symm ⟨e,he⟩⟩

end ExactPath.OrderedPattern
