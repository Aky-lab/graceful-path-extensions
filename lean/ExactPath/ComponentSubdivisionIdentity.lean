import ExactPath.ComponentSubdivisionMinorSites

/-! # Original identities and the unit-length specialization -/
namespace ExactPath.ComponentSubdivision
open ComponentQuotient
universe u
variable {V : Type u} (G : SimpleGraph V)

def sourceEdgeName (k : G.edgeSet → ℕ) : Vertex G k → Option G.edgeSet
  | .inl _ => none
  | .inr x => some x.1

/-- Unit replacement lengths recover the supplied actual graph, not only a tree
with the same order. -/
noncomputable def unitIso : full G (fun _ => 1) ≃g G where
  toEquiv := {
    toFun := fun x => match x with | .inl v => v | .inr ⟨_,j⟩ => Fin.elim0 j
    invFun := Sum.inl
    left_inv := by intro x; cases x with
      | inl x => rfl
      | inr x => exact Fin.elim0 x.2
    right_inv := fun _ => rfl }
  map_rel_iff' := by
    intro x y
    cases x with
    | inr x => exact Fin.elim0 x.2
    | inl x => cases y with
      | inr y => exact Fin.elim0 y.2
      | inl y =>
        change G.Adj x y ↔ ∃ e : G.edgeSet,1-1=0 ∧ s(x,y)=e.val
        constructor
        · intro h; exact ⟨⟨s(x,y),h⟩,rfl,rfl⟩
        · rintro ⟨e,_,he⟩
          change s(x,y) ∈ G.edgeSet
          rw [he]
          exact e.property

@[simp] theorem unitIso_old (v : V) : unitIso G (.inl v)=v := rfl

namespace Cut
variable {G} {F : Set (Sym2 V)} (P : Cut G F)
  (hG : G.IsAcyclic) (hF : F ⊆ G.edgeSet) (k : G.edgeSet → ℕ)

/-- Coordinate reversal never changes which original major edge owns an
interior vertex. -/
@[simp] theorem canonicalAssemblyIso_major_source (e : P.Major)
    (j : Fin (P.MajorLength hF k e)) :
    sourceEdgeName G k (P.canonicalAssemblyIso hG hF k (.inr ⟨e,j⟩)) =
      some (P.majorEdge hF e) := by
  change sourceEdgeName G k (orientationVertexEquiv G P.orientation (canonicalOrientation G) k
    (.inr ⟨P.majorEdge hF e,j⟩)) = _
  rw [orientationVertexEquiv_internal]
  rfl

/-- Nonmajor interiors retain both their actual component and their original
host-edge identity in the full subdivision. -/
@[simp] theorem canonicalAssemblyIso_minor_source (c : Component G F)
    (e : (componentGraph G F c).edgeSet) (j : Fin (k (seedEdge G F c e))) :
    sourceEdgeName G k (P.canonicalAssemblyIso hG hF k (.inl ⟨c,.inr ⟨e,j⟩⟩)) =
      some (seedEdge G F c e) := by
  change sourceEdgeName G k (orientationVertexEquiv G P.orientation (canonicalOrientation G) k
    (.inr ⟨seedEdge G F c e,j⟩)) = _
  rw [orientationVertexEquiv_internal]
  rfl

end Cut
end ExactPath.ComponentSubdivision
