import ExactPath.LeafInsertionGraph
import ExactPath.BlockJoinInterval

namespace ExactPath.LeafInsertion

def lengthAt (es : Order) (i : Fin es.length) : Nat :=
  (es.get i).2 - (es.get i).1

/-- A finite, executable test: all literal edge lengths are distinct. -/
def accepted (es : Order) : Bool := decide (Function.Injective (lengthAt es))

theorem LeafHistory.edgeAt_bijective {n es} (h : LeafHistory n es) :
    Function.Bijective (edgeAt h.bounded h.oriented) := by
  classical
  letI := Fintype.ofFinite (graph n es).edgeSet
  apply (Fintype.bijective_iff_surjective_and_card _).mpr
  refine ⟨edgeAt_surjective _ _, ?_⟩
  have hc := (SimpleGraph.isTree_iff_connected_and_card.mp h.graph_isTree).2
  have he := h.edge_count
  simp only [Nat.card_eq_fintype_card, Fintype.card_fin] at hc ⊢
  omega

theorem edgeAt_length {n es} (h : LeafHistory n es) (i : Fin es.length) :
    edgeLength (fun x : Fin n => x.val) (edgeAt h.bounded h.oriented i).val = lengthAt es i := by
  change Nat.dist (es.get i).1 (es.get i).2 = (es.get i).2 - (es.get i).1
  exact Nat.dist_eq_sub_of_le (Nat.le_of_lt (h.oriented _ (List.get_mem es i)))

/-- For any valid structural history, executable collision-freeness is exactly
actual graph gracefulness with the supplied identity ranks. No enumeration or
bounded-size hypothesis is used. -/
theorem LeafHistory.accepted_iff_graceful {n es} (h : LeafHistory (n+1) es) :
    accepted es = true ↔ IsGracefulOrder (graph (n+1) es) (Equiv.refl _) := by
  have hc : Nat.card (graph (n+1) es).edgeSet = n := by
    have := (SimpleGraph.isTree_iff_connected_and_card.mp h.graph_isTree).2
    simp only [Nat.card_fin] at this
    omega
  rw [isGracefulOrder_iff_length_injective _ hc]
  simp only [accepted, decide_eq_true_eq]
  constructor
  · intro ha a b hab
    obtain ⟨i,rfl⟩ := h.edgeAt_bijective.surjective a
    obtain ⟨j,rfl⟩ := h.edgeAt_bijective.surjective b
    have he : lengthAt es i = lengthAt es j := by
      change edgeLength (fun x : Fin (n+1) => x.val) _ = edgeLength (fun x : Fin (n+1) => x.val) _ at hab
      rw [edgeAt_length h i, edgeAt_length h j] at hab
      exact hab
    exact congrArg (edgeAt h.bounded h.oriented) (ha he)
  · intro hg i j hij
    apply h.edgeAt_bijective.injective
    apply hg
    change edgeLength (fun x : Fin (n+1) => x.val) _ = edgeLength (fun x : Fin (n+1) => x.val) _
    rw [edgeAt_length h i, edgeAt_length h j]
    exact hij

#print axioms LeafHistory.accepted_iff_graceful
end ExactPath.LeafInsertion
