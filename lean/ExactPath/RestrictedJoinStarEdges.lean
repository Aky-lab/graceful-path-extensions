import ExactPath.RestrictedJoinStar

namespace ExactPath.RestrictedStar
open Vertex

/-- Literal vertex enumeration, including the center and each arm endpoint. -/
def vertexEquiv (k d : ℕ) : Vertex k d ≃ Option (Fin k ⊕ Fin k ⊕ Fin d) where
  toFun
    | center => none
    | middle i => some (.inl i)
    | tip i => some (.inr (.inl i))
    | leaf i => some (.inr (.inr i))
  invFun
    | none => center
    | some (.inl i) => middle i
    | some (.inr (.inl i)) => tip i
    | some (.inr (.inr i)) => leaf i
  left_inv x := by cases x <;> rfl
  right_inv x := by rcases x with _ | (i | i | i) <;> rfl

@[simp] theorem card_vertices (k d : ℕ) : Fintype.card (Vertex k d) = 2*k+d+1 := by
  have := Fintype.card_congr (vertexEquiv k d)
  simp only [Fintype.card_option,Fintype.card_sum,Fintype.card_fin] at this
  omega

/-- Spokes, the matching edges on the long arms, and ordinary leaf edges. -/
def edge (k d : ℕ) : Fin k ⊕ Fin k ⊕ Fin d → (graph k d).edgeSet
  | .inl i => ⟨s(center,middle i),trivial⟩
  | .inr (.inl i) => ⟨s(middle i,tip i),rfl⟩
  | .inr (.inr i) => ⟨s(center,leaf i),trivial⟩

theorem edge_injective (k d : ℕ) : Function.Injective (edge k d) := by
  intro a b hab
  have hh := congrArg Subtype.val hab
  rcases a with a | a | a <;> rcases b with b | b | b <;>
    simp only [edge,Sym2.eq_iff] at hh <;> simp_all

theorem edge_surjective (k d : ℕ) : Function.Surjective (edge k d) := by
  rintro ⟨e,he⟩
  induction e using Sym2.inductionOn with
  | _ a b =>
    change Adj a b at he
    cases a <;> cases b <;> simp only [Adj] at he
    · exact ⟨.inl _,rfl⟩
    · exact ⟨.inr (.inr _),rfl⟩
    · refine ⟨.inl _,Subtype.ext Sym2.eq_swap⟩
    · subst_vars; exact ⟨.inr (.inl _),rfl⟩
    · subst_vars; exact ⟨.inr (.inl _),Subtype.ext Sym2.eq_swap⟩
    · exact ⟨.inr (.inr _),Subtype.ext Sym2.eq_swap⟩

noncomputable def edgeEquiv (k d : ℕ) : Fin k ⊕ Fin k ⊕ Fin d ≃ (graph k d).edgeSet :=
  Equiv.ofBijective (edge k d) ⟨edge_injective k d,edge_surjective k d⟩

theorem card_edges (k d : ℕ) : Nat.card (graph k d).edgeSet = 2*k+d := by
  have := Nat.card_congr (edgeEquiv k d)
  simp only [Nat.card_sum,Nat.card_fin] at this
  omega

theorem connected (k d : ℕ) : (graph k d).Connected := by
  have reach : ∀ x : Vertex k d, (graph k d).Reachable center x := by
    intro x
    cases x with
    | center => exact SimpleGraph.Reachable.refl _
    | middle i => exact (show (graph k d).Adj center (middle i) from trivial).reachable
    | tip i =>
      exact (show (graph k d).Adj center (middle i) from trivial).reachable.trans
        (show (graph k d).Adj (middle i) (tip i) from rfl).reachable
    | leaf i => exact (show (graph k d).Adj center (leaf i) from trivial).reachable
  letI : Nonempty (Vertex k d) := ⟨center⟩
  exact ⟨fun a b => (reach a).symm.trans (reach b)⟩

theorem isTree (k d : ℕ) : (graph k d).IsTree := by
  apply SimpleGraph.isTree_iff_connected_and_card.mpr
  refine ⟨connected k d,?_⟩
  rw [card_edges,Nat.card_eq_fintype_card,card_vertices]

end ExactPath.RestrictedStar
