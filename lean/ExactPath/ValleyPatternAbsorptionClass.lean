import ExactPath.ValleyPatternClassIso
import ExactPath.ValleyPatternAbsorptionWeights

/-! # Actual survivor patterns on the bounded-coordinate absorbed host -/
namespace ExactPath.ValleyPattern
open ComponentQuotient ComponentSubdivision ComponentAbsorption
universe u
variable {V : Type u} [Fintype V] (G : SimpleGraph V) (O : Orientation G)
  (b : G.edgeSet → ℕ) (hG : G.IsTree) (M : Set G.edgeSet) (hb : ∀ e ∈ M,b e=0)
attribute [local instance] Classical.propDecidable
variable (P : HostPattern G M)

noncomputable def LeafSpine.absorb : HostPattern (Host G O b) (remainingSites G O b hG M) := by
  letI : Fintype (Component G (originalCut G M)) := Fintype.ofFinite _
  letI : Fintype (Component (Host G O b) (liftedCut G O b hG M)) := Fintype.ofFinite _
  exact P.mapIso _ _ (collapseQuotientIso G O b hG M hb).symm

 theorem LeafSpine.absorb_admissible (n : G.edgeSet → ℕ)
    (ha : CountsAdmissible G M hG P n) :
    CountsAdmissible (Host G O b) (remainingSites G O b hG M)
      (ComponentSubdivision.isTree G O b hG) (P.absorb G O b hG M hb)
      (freshCount G O b n hG) := by
  letI : Fintype (Component G (originalCut G M)) := Fintype.ofFinite _
  letI : Fintype (Component (Host G O b) (liftedCut G O b hG M)) := Fintype.ofFinite _
  change (P.mapIso _ _ (collapseQuotientIso G O b hG M hb).symm).Admissible _ _ _
  apply LeafSpine.mapIso_admissible
    (quotient G (originalCut G M)) (quotient (Host G O b) (liftedCut G O b hG M)) P
    (collapseQuotientIso G O b hG M hb).symm
    (quotient_isTree G (originalCut G M) hG (originalCut_subset G M))
  · intro x y hxy
    have hs := (collapseQuotientIso G O b hG M hb).symm.map_rel_iff.mpr hxy
    have hh := absorbed_rawWeight G O b n hG M hb hs
    simpa only [RelIso.apply_symm_apply] using hh
  · exact ha

end ExactPath.ValleyPattern
