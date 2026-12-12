import ExactPath.ComponentMinorPatternIso
import ExactPath.TreeBranchPatternSubtree
import ExactPath.ComponentAbsorptionPatternCut

/-! # Minor seed patterns inherit the ambient designated-pattern leaf bound -/
namespace ExactPath.ComponentMinorPattern
open ComponentSubdivision ComponentQuotient TreeBranchPattern ComponentAbsorption
universe u
variable {V : Type u} (G : SimpleGraph V) (F K : Set (Sym2 V))
  (hK : K ⊆ G.edgeSet) (c : Component G F)

/-- The local designated sites as actual edges of the fixed component host. -/
def actualSites : Set (componentGraph G F c).edgeSet :=
  {e | e.val ∈ minorSites G F K c}

/-- The actual-edge and unordered-edge versions of the same local sites. -/
def actualSitesEquiv : actualSites G F K c ≃ minorSites G F K c where
  toFun e := ⟨e.val.val,e.property⟩
  invFun e := ⟨⟨e.val,minorSites_subset G F K hK c e.property⟩,e.property⟩
  left_inv _ := rfl
  right_inv _ := rfl

include hK in
 theorem actualSites_cut : originalCut (componentGraph G F c) (actualSites G F K c)=
    minorSites G F K c := by
  ext e
  constructor
  · rintro ⟨f,hf,rfl⟩
    exact hf
  · intro he
    exact ⟨⟨e,minorSites_subset G F K hK c he⟩,he,rfl⟩

variable [Finite V] (hFK : F ⊆ K) (hG : G.IsTree)

include hG hFK hK in
/-- Every minor seed's actual remaining-site pattern is an induced subtree of
the original designated-edge pattern, so its leaf count cannot increase. -/
theorem local_pattern_leaves_le :
    Nat.card (Leaves (quotient (componentGraph G F c)
      (originalCut (componentGraph G F c) (actualSites G F K c))))≤
      Nat.card (Leaves (quotient G K)) := by
  rw [actualSites_cut G F K hK c]
  rw [Nat.card_congr (isoLeaves _ (localQuotientIso G F K hFK hG hK c))]
  exact subtree_card_leaves_le (quotient G K) {d | coarseMap G F K hFK d=c}
    (quotient_isTree G K hG hK) (coarseGroupGraph_isTree G F K hFK hG hK c).connected

include hG hFK hK in
 theorem local_pattern_four_leaves (hle : Nat.card (Leaves (quotient G K))≤4) :
    Nat.card (Leaves (quotient (componentGraph G F c)
      (originalCut (componentGraph G F c) (actualSites G F K c))))≤4 :=
  (local_pattern_leaves_le G F K hK c hFK hG).trans hle

include hG hFK hK in
/-- Every component with minor sites has strictly fewer sites once the major
cut is nonempty. This bound is on actual local edge identities. -/
theorem actualSites_card_lt (hF : F.Nonempty) :
    Nat.card (actualSites G F K c)<Nat.card K := by
  rw [Nat.card_congr (actualSitesEquiv G F K hK c)]
  exact minorSite_card_lt G F K hG.isAcyclic hK hFK hF c

end ExactPath.ComponentMinorPattern
