import ExactPath.PacketContraction
import ExactPath.ConnectorGraph

namespace ExactPath.DecoratedContraction
open scoped BigOperators
universe u v

/-- Every old seed vertex and every connector-interior vertex has its own ID.
The natural length parameter counts internal vertices, so the connector has
exactly one more edge. -/
abbrev Vertex {I : Type u} {root : I} (V : I → Type v)
    (length : {i : I // i≠root} → ℕ) := (Σ i,V i) ⊕ (Σ e,Fin (length e))

variable {I : Type u} {Q : SimpleGraph I} {root : I}
    (E : RootedEdgeEncoding Q root) (V : I → Type v) (G : ∀ i,SimpleGraph (V i))
    (parentPort : ∀ e : {i : I // i≠root},V (E.parent e.val))
    (childPort : ∀ e : {i : I // i≠root},V e.val)
    (length : {i : I // i≠root} → ℕ)

/-- The requested graph: disjoint actual seeds, joined at specified old vertices
by the independently requested paths. No packet layout occurs in this definition. -/
def graph : SimpleGraph (Vertex V length) where
  Adj x y := match x,y with
    | .inl x,.inl y =>
      (∃ h : x.1=y.1,(G x.1).Adj x.2 (h.symm ▸ y.2)) ∨
      (∃ e,length e=0 ∧ x=⟨E.parent e.val,parentPort e⟩ ∧ y=⟨e.val,childPort e⟩) ∨
      (∃ e,length e=0 ∧ y=⟨E.parent e.val,parentPort e⟩ ∧ x=⟨e.val,childPort e⟩)
    | .inl x,.inr y =>
      (x=⟨E.parent y.1.val,parentPort y.1⟩ ∧ y.2.val=0) ∨
      (x=⟨y.1.val,childPort y.1⟩ ∧ y.2.val+1=length y.1)
    | .inr x,.inl y =>
      (y=⟨E.parent x.1.val,parentPort x.1⟩ ∧ x.2.val=0) ∨
      (y=⟨x.1.val,childPort x.1⟩ ∧ x.2.val+1=length x.1)
    | .inr x,.inr y => x.1=y.1 ∧ (x.2.val+1=y.2.val ∨ y.2.val+1=x.2.val)
  symm := by
    intro x y h
    cases x with
    | inl x =>
      cases y with
      | inl y =>
        rcases h with ⟨h,ha⟩ | h | h
        · left
          refine ⟨h.symm,?_⟩
          cases x; cases y
          dsimp at h
          subst h
          exact (G _).symm ha
        · exact Or.inr (Or.inr h)
        · exact Or.inr (Or.inl h)
      | inr y => exact h
    | inr x =>
      cases y with
      | inl y => exact h
      | inr y => exact ⟨h.1.symm,h.2.symm⟩
  loopless := ⟨by
    intro x h
    cases x with
    | inl x =>
      rcases h with ⟨h,ha⟩ | ⟨e,_,hx,hy⟩ | ⟨e,_,hx,hy⟩
      · exact (G x.1).ne_of_adj ha rfl
      all_goals
        have he := congrArg Sigma.fst (hx.symm.trans hy)
        have hr := E.parent_lt e.val e.property
        dsimp at he
        rw [he] at hr
        omega
    | inr x => rcases h.2 with h | h <;> omega⟩

 theorem seed_adj (i : I) (x y : V i) :
    (graph E V G parentPort childPort length).Adj (.inl ⟨i,x⟩) (.inl ⟨i,y⟩) ↔ (G i).Adj x y := by
  constructor
  · intro h
    rcases h with ⟨h,ha⟩ | ⟨e,_,hx,hy⟩ | ⟨e,_,hy,hx⟩
    · exact ha
    all_goals
      have hx' := congrArg Sigma.fst hx
      have hy' := congrArg Sigma.fst hy
      have hr := E.parent_lt e.val e.property
      dsimp at hx' hy'
      have he : E.parent e.val=e.val := by first | exact hx'.symm.trans hy' | exact hy'.symm.trans hx'
      rw [he] at hr
      omega
  · intro h
    exact Or.inl ⟨rfl,h⟩

 theorem connector_adj (e : {i : I // i≠root}) (x y : Fin (length e)) :
    (graph E V G parentPort childPort length).Adj (.inr ⟨e,x⟩) (.inr ⟨e,y⟩) ↔
      (SimpleGraph.pathGraph (length e)).Adj x y := by
  simp [graph,SimpleGraph.pathGraph_adj]

 theorem vertex_card [Fintype I] [∀i,Fintype (V i)] [DecidableEq I] :
    Nat.card (Vertex V length)=(∑i,Nat.card (V i))+(∑e,length e) := by
  rw [Nat.card_sum,Nat.card_sigma,Nat.card_sigma]
  simp

end ExactPath.DecoratedContraction
