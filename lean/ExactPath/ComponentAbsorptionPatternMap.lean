import ExactPath.ComponentAbsorptionPatternCut

/-! # The actual component map after absorbing fixed interiors -/
namespace ExactPath.ComponentAbsorption
open ComponentSubdivision ComponentQuotient
universe u
variable {V : Type u} [Finite V] (G : SimpleGraph V) (O : Orientation G)
  (b : G.edgeSet → ℕ) (hG : G.IsTree) (M : Set G.edgeSet) (hb : ∀ e ∈ M,b e=0)

/-- A fixed interior belongs to the same original remaining component as its
source edge. This map preserves the original identities of old vertices. -/
def collapseVertex : Vertex G b → Component G (originalCut G M)
  | .inl v => componentOf G (originalCut G M) v
  | .inr ⟨e,_⟩ => componentOf G (originalCut G M) (O.left e)

omit [Finite V] in
 theorem source_endpoints_same (e : G.edgeSet) (he : e ∉ M) :
    componentOf G (originalCut G M) (O.left e)=
      componentOf G (originalCut G M) (O.right e) := by
  apply SimpleGraph.ConnectedComponent.sound
  apply SimpleGraph.Adj.reachable
  rw [SimpleGraph.deleteEdges_adj]
  constructor
  · change s(O.left e,O.right e) ∈ G.edgeSet
    rw [O.endpoints]
    exact e.property
  · rw [O.endpoints,originalCut_mem]
    exact he

include hb in
 theorem collapseVertex_adj {x y : Vertex G b}
    (hxy : (remainder (Host G O b) (liftedCut G O b hG M)).Adj x y) :
    collapseVertex G O b M x=collapseVertex G O b M y := by
  rw [SimpleGraph.deleteEdges_adj] at hxy
  cases x with
  | inl x => cases y with
    | inl y =>
      obtain ⟨e,_,he⟩ := hxy.1
      apply SimpleGraph.ConnectedComponent.sound
      apply SimpleGraph.Adj.reachable
      rw [SimpleGraph.deleteEdges_adj]
      constructor
      · change s(x,y) ∈ G.edgeSet
        rw [he]
        exact e.property
      · intro hs
        exact hxy.2 ((liftedCut_old_iff G M O b hG hb s(x,y)).mpr hs)
    | inr y =>
      rcases y with ⟨e,j⟩
      have hne : e ∉ M := fun he => by have := j.isLt; have := hb e he; omega
      rcases hxy.1 with ⟨hx,_⟩ | ⟨hx,_⟩
      · change componentOf G (originalCut G M) x=componentOf G (originalCut G M) (O.left e)
        rw [hx]
      · change componentOf G (originalCut G M) x=componentOf G (originalCut G M) (O.left e)
        rw [hx]
        exact (source_endpoints_same G O M e hne).symm
  | inr x => cases y with
    | inl y =>
      rcases x with ⟨e,j⟩
      have hne : e ∉ M := fun he => by have := j.isLt; have := hb e he; omega
      rcases hxy.1 with ⟨hy,_⟩ | ⟨hy,_⟩
      · change componentOf G (originalCut G M) (O.left e)=componentOf G (originalCut G M) y
        rw [hy]
      · change componentOf G (originalCut G M) (O.left e)=componentOf G (originalCut G M) y
        rw [hy]
        exact source_endpoints_same G O M e hne
    | inr y =>
      rcases x with ⟨e,i⟩
      rcases y with ⟨f,j⟩
      have he : e=f := hxy.1.1
      subst f
      rfl

include hb in
 theorem collapseVertex_walk {x y : Vertex G b}
    (w : (remainder (Host G O b) (liftedCut G O b hG M)).Walk x y) :
    collapseVertex G O b M x=collapseVertex G O b M y := by
  induction w with
  | nil => rfl
  | cons h w ih => exact (collapseVertex_adj G O b hG M hb h).trans ih

/-- The component map is constructed from actual surviving walks. -/
def collapseComponent : Component (Host G O b) (liftedCut G O b hG M) →
    Component G (originalCut G M) :=
  SimpleGraph.ConnectedComponent.lift (collapseVertex G O b M)
    (fun _ _ w _ => collapseVertex_walk G O b hG M hb w)

@[simp] theorem collapseComponent_old (v : V) :
    collapseComponent G O b hG M hb
      (componentOf (Host G O b) (liftedCut G O b hG M) (.inl v))=
        componentOf G (originalCut G M) v := rfl

 theorem collapseComponent_surjective : Function.Surjective (collapseComponent G O b hG M hb) := by
  intro c
  induction c using SimpleGraph.ConnectedComponent.ind with
  | h v => exact ⟨componentOf (Host G O b) (liftedCut G O b hG M) (.inl v),rfl⟩

/-- Equal exact cut cardinalities make the constructed surjection bijective. -/
theorem collapseComponent_bijective : Function.Bijective (collapseComponent G O b hG M hb) := by
  apply (collapseComponent_surjective G O b hG M hb).bijective_of_nat_card_le
  have hH := card_components (Host G O b) (liftedCut G O b hG M)
    (ComponentSubdivision.isTree G O b hG) (liftedCut_subset G O b hG M)
  have hO := card_components G (originalCut G M) hG (originalCut_subset G M)
  have hc := liftedCut_card G O b hG M hb
  have ho := originalCut_card G M
  omega

noncomputable def collapseComponentEquiv : Component (Host G O b) (liftedCut G O b hG M) ≃
    Component G (originalCut G M) :=
  Equiv.ofBijective _ (collapseComponent_bijective G O b hG M hb)

@[simp] theorem collapseComponentEquiv_old (v : V) :
    collapseComponentEquiv G O b hG M hb
      (componentOf (Host G O b) (liftedCut G O b hG M) (.inl v))=
        componentOf G (originalCut G M) v := rfl

end ExactPath.ComponentAbsorption
