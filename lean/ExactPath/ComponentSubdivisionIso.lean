import ExactPath.ComponentSubdivisionAdjacency
import ExactPath.ComponentSubdivisionOrientation

/-! # Literal full-host identification with the actual decorated major quotient -/
namespace ExactPath.ComponentSubdivision
open ComponentQuotient
universe u
variable {V : Type u} {G : SimpleGraph V} {F : Set (Sym2 V)}
namespace Cut
variable (P : Cut G F) (hG : G.IsAcyclic) (hF : F ⊆ G.edgeSet) (k : G.edgeSet → ℕ)

/-- Actual component seeds, original ports, and exactly the major edge interiors
reassemble the literal full subdivision. No graph representation is assumed. -/
noncomputable def assemblyIso : P.decoratedGraph hF k ≃g graph G P.orientation k where
  toEquiv := P.vertexEquiv hG hF k
  map_rel_iff' := by
    intro x y
    cases x with
    | inl x =>
      rcases x with ⟨c,x⟩
      cases x with
      | inl x => cases y with
        | inl y =>
          rcases y with ⟨d,y⟩
          cases y with
          | inl y => exact P.old_adj hG hF k ⟨c,x⟩ ⟨d,y⟩
          | inr y => exact P.old_minor_adj hF k c d x y.1 y.2
        | inr y => exact P.old_major_adj hF k c x y.1 y.2
      | inr x => cases y with
        | inl y =>
          rcases y with ⟨d,y⟩
          cases y with
          | inl y =>
            rw [(graph G P.orientation k).adj_comm,(P.decoratedGraph hF k).adj_comm]
            exact P.old_minor_adj hF k d c y x.1 x.2
          | inr y => exact P.minor_minor_adj hG hF k c d x.1 y.1 x.2 y.2
        | inr y =>
          exact iff_of_false (P.minor_major_not_adj hG hF k c x.1 x.2 y.1 y.2)
            (P.decorated_minor_major_not_adj hF k c x.1 x.2 y.1 y.2)
    | inr x => cases y with
      | inl y =>
        rcases y with ⟨d,y⟩
        cases y with
        | inl y =>
          rw [(graph G P.orientation k).adj_comm,(P.decoratedGraph hF k).adj_comm]
          exact P.old_major_adj hF k d y x.1 x.2
        | inr y =>
          rw [(graph G P.orientation k).adj_comm,(P.decoratedGraph hF k).adj_comm]
          exact iff_of_false (P.minor_major_not_adj hG hF k d y.1 y.2 x.1 x.2)
            (P.decorated_minor_major_not_adj hF k d y.1 y.2 x.1 x.2)
      | inr y =>
        change (P.majorEdge hF x.1=P.majorEdge hF y.1 ∧ _) ↔ (x.1=y.1 ∧ _)
        rw [(P.majorEdge_injective hF).eq_iff]

@[simp] theorem assemblyIso_old (c : Component G F) (v : Fiber G F c) :
    P.assemblyIso hG hF k (.inl ⟨c,.inl v⟩)=.inl v.val := rfl

/-- The full-host source uses a cut-independent canonical orientation; composing
with explicit coordinate reversals removes the auxiliary quotient rooting. -/
noncomputable def canonicalAssemblyIso :
    P.decoratedGraph hF k ≃g graph G (canonicalOrientation G) k :=
  (P.assemblyIso hG hF k).trans (orientationIso G P.orientation (canonicalOrientation G) k)

@[simp] theorem canonicalAssemblyIso_old (c : Component G F) (v : Fiber G F c) :
    P.canonicalAssemblyIso hG hF k (.inl ⟨c,.inl v⟩)=.inl v.val := rfl

end Cut

/-- The literal full subdivision of an actual graph by positive edge lengths. -/
noncomputable def full (G : SimpleGraph V) (L : G.edgeSet → ℕ) :
    SimpleGraph (Vertex G (fun e => L e-1)) :=
  graph G (canonicalOrientation G) (fun e => L e-1)

/-- Rooting, actual component seeds, source-edge correspondence and original
ports are all derived internally from the finite host tree and major-edge set. -/
noncomputable def actualIso [Finite V] (G : SimpleGraph V) (F : Set (Sym2 V))
    (hG : G.IsTree) (hF : F ⊆ G.edgeSet) (L : G.edgeSet → ℕ) :
    (Cut.ofTree G F hG hF).decoratedGraph hF (fun e => L e-1) ≃g full G L :=
  (Cut.ofTree G F hG hF).canonicalAssemblyIso hG.isAcyclic hF (fun e => L e-1)

@[simp] theorem actualIso_old [Finite V] (G : SimpleGraph V) (F : Set (Sym2 V))
    (hG : G.IsTree) (hF : F ⊆ G.edgeSet) (L : G.edgeSet → ℕ)
    (c : Component G F) (v : Fiber G F c) :
    actualIso G F hG hF L (.inl ⟨c,.inl v⟩)=.inl v.val := rfl

 theorem major_connector_length [Finite V] (G : SimpleGraph V) (F : Set (Sym2 V))
    (hG : G.IsTree) (hF : F ⊆ G.edgeSet) (L : G.edgeSet → ℕ) (hL : ∀ e,0<L e)
    (e : (Cut.ofTree G F hG hF).Major) :
    (Cut.ofTree G F hG hF).MajorLength hF (fun e => L e-1) e + 1 =
      L ((Cut.ofTree G F hG hF).majorEdge hF e) := by
  have := hL ((Cut.ofTree G F hG hF).majorEdge hF e)
  dsimp [Cut.MajorLength]
  omega

 theorem full_isTree [Finite V] (G : SimpleGraph V) (hG : G.IsTree) (L : G.edgeSet → ℕ) :
    (full G L).IsTree := isTree G (canonicalOrientation G) (fun e => L e-1) hG

end ExactPath.ComponentSubdivision
