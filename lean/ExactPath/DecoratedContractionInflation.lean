import ExactPath.DecoratedContractionMarks

namespace ExactPath.DecoratedContraction
universe u v w

/-- Replace each spine vertex by its literal graph. Each directed spine
incidence selects the actual local endpoint used by that edge. -/
def inflate {I : Type u} (Q : SimpleGraph I) (V : I → Type v)
    (G : ∀ i,SimpleGraph (V i)) (port : ∀ i j,Q.Adj i j → V i) :
    SimpleGraph (Σi,V i) where
  Adj x y :=
    (∃ h : x.1=y.1,(G x.1).Adj x.2 (h.symm ▸ y.2)) ∨
    (∃ h : Q.Adj x.1 y.1,x.2=port x.1 y.1 h ∧ y.2=port y.1 x.1 h.symm)
  symm := by
    intro x y h
    rcases h with ⟨h,ha⟩ | ⟨h,hx,hy⟩
    · left
      refine ⟨h.symm,?_⟩
      cases x; cases y
      dsimp at h
      subst h
      exact (G _).symm ha
    · exact Or.inr ⟨h.symm,hy,hx⟩
  loopless := ⟨by
    intro x h
    rcases h with ⟨h,ha⟩ | ⟨h,_,_⟩
    · exact (G x.1).ne_of_adj ha rfl
    · exact Q.ne_of_adj h rfl⟩

 theorem inflate_same {I : Type u} (Q : SimpleGraph I) (V : I → Type v)
    (G : ∀ i,SimpleGraph (V i)) (port : ∀ i j,Q.Adj i j → V i)
    (i : I) (x y : V i) :
    (inflate Q V G port).Adj ⟨i,x⟩ ⟨i,y⟩ ↔ (G i).Adj x y := by
  constructor
  · rintro (⟨h,ha⟩ | ⟨h,_,_⟩)
    · exact ha
    · exact (Q.ne_of_adj h rfl).elim
  · intro h
    exact Or.inl ⟨rfl,h⟩

/-- Functoriality transports local IDs and incidence ports along the computed
spine isomorphism. This is a helper, not an isomorphism premise in the final lift. -/
def inflateIso {I : Type u} {J : Type v} {Q : SimpleGraph I} {R : SimpleGraph J}
    (e : Q ≃g R) (V : J → Type w) (G : ∀ j,SimpleGraph (V j))
    (port : ∀ i j,R.Adj i j → V i) :
    inflate Q (fun i => V (e i)) (fun i => G (e i))
      (fun i j h => port (e i) (e j) (e.map_adj_iff.mpr h)) ≃g inflate R V G port where
  toEquiv := Equiv.sigmaCongrLeft e.toEquiv
  map_rel_iff' := by
    rintro ⟨i,x⟩ ⟨j,y⟩
    dsimp only [Equiv.sigmaCongrLeft,inflate]
    constructor
    · rintro (⟨h,ha⟩ | ⟨h,hx,hy⟩)
      · have hij := e.injective h
        change i=j at hij
        subst j
        exact Or.inl ⟨rfl,ha⟩
      · exact Or.inr ⟨e.map_adj_iff.mp h,hx,hy⟩
    · rintro (⟨h,ha⟩ | ⟨h,hx,hy⟩)
      · subst j
        exact Or.inl ⟨rfl,ha⟩
      · exact Or.inr ⟨e.map_adj_iff.mpr h,hx,hy⟩

end ExactPath.DecoratedContraction
