import ExactPath.ValleyPatternSpine
import ExactPath.ValleyPatternContraction

/-! # Single pendants under actual edge contraction -/
namespace ExactPath.ValleyPattern
open ComponentQuotient
universe u
variable {V : Type u} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
variable (P : Spine G) (K : Set (Sym2 V))

/-- A retained single pendant remains an actual singleton component. -/
theorem retained_pendant_singleton (v : P.Off)
    (keep : s(v.val,P.attachment G v) ∈ K) {x : V}
    (hx : componentOf G K x = componentOf G K v.val) : x = v.val := by
  apply component_eq_at_retained_vertex G K (v := v.val) _ hx
  intro y hy
  rw [P.neighbor_eq_attachment G v hy]
  exact keep

/-- A contracted pendant belongs to the component of its original spine
attachment; no new junction or component is created. -/
theorem contracted_pendant_component (v : P.Off)
    (drop : s(v.val,P.attachment G v) ∉ K) :
    componentOf G K v.val = componentOf G K (P.attachment G v) :=
  SimpleGraph.ConnectedComponent.sound
    ((SimpleGraph.deleteEdges_adj.mpr ⟨P.attachment_adj G v,drop⟩).reachable)

/-- Every actual contracted vertex is a spine component or a retained original
pendant. In particular there are no hidden off-spine components. -/
theorem contracted_vertex_cases (c : Component G K) :
    (∃ x, x ∈ P.walk.support ∧ componentOf G K x = c) ∨
    ∃ v : P.Off, s(v.val,P.attachment G v) ∈ K ∧ componentOf G K v.val = c := by
  classical
  induction c using SimpleGraph.ConnectedComponent.ind with
  | h x =>
    by_cases hx : x ∈ P.walk.support
    · exact Or.inl ⟨x,hx,rfl⟩
    · let v : P.Off := ⟨x,hx⟩
      by_cases hk : s(v.val,P.attachment G v) ∈ K
      · exact Or.inr ⟨v,hk,rfl⟩
      · exact Or.inl ⟨P.attachment G v,P.attachment_mem G v,
          (contracted_pendant_component G P K v hk).symm⟩

/-- A retained pendant has exactly its old attachment as quotient neighbor. -/
theorem retained_pendant_adj_iff (hG : G.IsAcyclic) (hK : K ⊆ G.edgeSet)
    (v : P.Off) (keep : s(v.val,P.attachment G v) ∈ K) (c : Component G K) :
    (quotient G K).Adj (componentOf G K v.val) c ↔
      c = componentOf G K (P.attachment G v) := by
  have hall : ∀ y, G.Adj v.val y → s(v.val,y) ∈ K := by
    intro y hy
    rw [P.neighbor_eq_attachment G v hy]
    exact keep
  rw [retained_junction_adj_iff G K hG hK hall c]
  constructor
  · rintro ⟨y,hy,rfl⟩
    rw [P.neighbor_eq_attachment G v hy]
  · rintro rfl
    exact ⟨P.attachment G v,P.attachment_adj G v,rfl⟩

/-- Retained pendants never merge into any original spine component. -/
theorem retained_pendant_not_spine (v : P.Off)
    (keep : s(v.val,P.attachment G v) ∈ K) {x : V} (hx : x ∈ P.walk.support) :
    componentOf G K v.val ≠ componentOf G K x := by
  intro he
  have h := retained_pendant_singleton G P K v keep he.symm
  exact v.property (h ▸ hx)

end ExactPath.ValleyPattern
