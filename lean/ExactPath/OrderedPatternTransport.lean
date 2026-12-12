import ExactPath.OrderedPatternData
import ExactPath.ComponentAbsorptionPatternIso
import ExactPath.ComponentMinorPatternIso

/-! # Ordered data on the actual absorption and minor-pattern quotients -/
namespace ExactPath.OrderedPattern
open ComponentQuotient ComponentAbsorption ComponentSubdivision
universe u v
namespace Data
variable {V : Type u} {W : Type v} {G : SimpleGraph V} {H : SimpleGraph W}

/-- Reindex the actual data through an already proved graph isomorphism. -/
noncomputable def pullback (D : Data G) (A : H ≃g G) : Data H where
  root := A.symm D.root
  side e := D.side (A.mapEdgeSet e)
  sides := by
    intro e f v he hf hv
    apply D.sides _ _ (A v) (Sym2.mem_map.mpr ⟨v,he,rfl⟩)
      (Sym2.mem_map.mpr ⟨v,hf,rfl⟩)
    intro h
    exact hv (A.symm_apply_apply v ▸ congrArg A.symm h)
  rank e := D.rank (A.mapEdgeSet e)
  rank_injective := D.rank_injective.comp A.mapEdgeSet.injective
  ancestor_before := by
    intro e f h
    have hh := (iso_strictAncestor_iff A (A.symm D.root) e.val f.val).mpr h
    rw [A.apply_symm_apply] at hh
    exact D.ancestor_before _ _ hh

variable [Finite V] (G : SimpleGraph V) (F K : Set (Sym2 V)) (hFK : F ⊆ K)
  (hG : G.IsTree) (hK : K ⊆ G.edgeSet) (D : Data (quotient G K))

/-- Retain only the specified original major edges. The refinement isomorphism
and contracted ancestry are derived from the actual original graph. -/
noncomputable def coarsen : Data (quotient G F) :=
  (D.contract (coarseEdges G F K) (quotient_isTree G K hG hK).isAcyclic
    (coarseEdges_subset G F K hFK hG.isAcyclic hK)).pullback
      (refinementQuotientIso G F K hFK hK hG).symm

/-- The original minor-component site's quotient gets its data by the proved
local quotient isomorphism, not by any ancestry or ordering provider. -/
noncomputable def minor (c : Component G F) :
    Data (quotient (componentGraph G F c) (minorSites G F K c)) :=
  (D.component (coarseEdges G F K)
    ((refinementComponentEquiv G F K hFK hG.isAcyclic hK).symm c)
    (quotient_isTree G K hG hK)).pullback
      ((ComponentMinorPattern.localQuotientIso G F K hFK hG hK c).trans
        (coarseGroupIso G F K hFK hG.isAcyclic hK c).symm)

end Data

/-- After fixing and absorbing bounded source coordinates, the actual
surviving-site quotient inherits root, sides, and strict ancestor order. -/
noncomputable def boundedAbsorptionData {V : Type u} [Finite V]
    (G : SimpleGraph V) (O : Orientation G) (b : G.edgeSet → ℕ)
    (hG : G.IsTree) (S M : Set G.edgeSet) (hMS : M ⊆ S)
    (hb : ∀e ∈ M,b e=0) (D : Data (quotient G (originalCut G S))) :
    Data (quotient (Host G O b) (liftedCut G O b hG M)) :=
  (D.coarsen G (originalCut G M) (originalCut G S)
    (Set.image_mono hMS) hG (originalCut_subset G S)).pullback
      (collapseQuotientIso G O b hG M hb)

end ExactPath.OrderedPattern
