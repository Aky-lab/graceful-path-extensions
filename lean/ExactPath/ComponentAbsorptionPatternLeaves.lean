import ExactPath.ComponentAbsorptionPatternIso
import ExactPath.ComponentQuotientRefinementIso
import ExactPath.TreeBranchPatternLeaves

/-! # Fixed-coordinate absorption preserves the designated pattern leaf bound -/
namespace ExactPath.ComponentAbsorption
open ComponentSubdivision ComponentQuotient TreeBranchPattern
universe u
variable {V : Type u} [Finite V] (G : SimpleGraph V) (O : Orientation G)
  (b : G.edgeSet → ℕ) (hG : G.IsTree) (M S : Set G.edgeSet)
  (hb : ∀ e ∈ M,b e=0) (hMS : M ⊆ S)

/-- The absorbed host's actual remaining-site pattern is an explicit edge
contraction of the original designated-site pattern. -/
noncomputable def absorbedPatternContractionIso :
    quotient (Host G O b) (liftedCut G O b hG M) ≃g
      quotient (quotient G (originalCut G S))
        (coarseEdges G (originalCut G M) (originalCut G S)) :=
  (collapseQuotientIso G O b hG M hb).trans
    (refinementQuotientIso G (originalCut G M) (originalCut G S)
      (Set.image_mono hMS) (originalCut_subset G S) hG).symm

include hb hMS in
/-- In particular the four-leaf hypothesis survives bounded-coordinate
absorption, with no leaf-bound provider for the new host. -/
theorem absorbed_pattern_leaves_le :
    Nat.card (Leaves (quotient (Host G O b) (liftedCut G O b hG M)))≤
      Nat.card (Leaves (quotient G (originalCut G S))) := by
  rw [Nat.card_congr (isoLeaves _ (absorbedPatternContractionIso G O b hG M S hb hMS))]
  exact quotient_card_leaves_le (quotient G (originalCut G S))
    (coarseEdges G (originalCut G M) (originalCut G S))
    (quotient_isTree G (originalCut G S) hG (originalCut_subset G S))
    (coarseEdges_subset G (originalCut G M) (originalCut G S)
      (Set.image_mono hMS) hG.isAcyclic (originalCut_subset G S))

include hb hMS in
 theorem absorbed_pattern_four_leaves
    (hle : Nat.card (Leaves (quotient G (originalCut G S)))≤4) :
    Nat.card (Leaves (quotient (Host G O b) (liftedCut G O b hG M)))≤4 :=
  (absorbed_pattern_leaves_le G O b hG M S hb hMS).trans hle

end ExactPath.ComponentAbsorption
