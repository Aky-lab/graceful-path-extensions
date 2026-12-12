import ExactPath.ComponentQuotientRefinementPaths

/-! # Rooted edge separation survives actual tree contraction

An edge is a strict ancestor of another precisely when deleting the first
separates both endpoints of the second from the root. This description uses
actual original edges and is independent of orientations or parent providers.
-/
namespace ExactPath.OrderedPattern
open ComponentQuotient
universe u
variable {V : Type u} (G : SimpleGraph V)

/-- Strict rooted edge ancestry, expressed entirely by edge deletion. -/
def StrictAncestor (r : V) (e f : Sym2 V) : Prop :=
  e ≠ f ∧ ∀ v ∈ f, ¬ (G.deleteEdges {e}).Reachable r v

/-- Contracting all edges outside `K` preserves deletion-separation for each
surviving original edge. The root is its actual component, not a chosen port. -/
theorem contraction_reachable_iff (K : Set (Sym2 V)) (hG : G.IsAcyclic)
    (hK : K ⊆ G.edgeSet) {e : Sym2 V} (he : e ∈ K) (x y : V) :
    ((quotient G K).deleteEdges {e.map (componentOf G K)}).Reachable
      (componentOf G K x) (componentOf G K y) ↔
    (G.deleteEdges {e}).Reachable x y := by
  have hsub : ({e} : Set (Sym2 V)) ⊆ K := by simpa using he
  have hcut : coarseEdges G {e} K = {e.map (componentOf G K)} := by
    simp [coarseEdges]
  rw [← hcut, ← coarseMap_eq_iff_minor_reachable G {e} K hsub hG hK]
  exact SimpleGraph.ConnectedComponent.eq

/-- The strict ancestor relation of any two surviving edges is exactly the
original relation. Both edges retain their unordered endpoint identities. -/
theorem contraction_strictAncestor_iff (K : Set (Sym2 V)) (hG : G.IsAcyclic)
    (hK : K ⊆ G.edgeSet) (r : V) {e f : Sym2 V} (he : e ∈ K) (hf : f ∈ K) :
    StrictAncestor (quotient G K) (componentOf G K r)
      (e.map (componentOf G K)) (f.map (componentOf G K)) ↔
    StrictAncestor G r e f := by
  induction f using Sym2.inductionOn with
  | _ x y =>
    have hne : e.map (componentOf G K) ≠ (s(x,y)).map (componentOf G K) ↔
        e ≠ s(x,y) := by
      constructor
      · intro h h'; exact h (congrArg (Sym2.map (componentOf G K)) h')
      · intro h h'; exact h (selected_edge_map_injective G K hG hK he hf h')
    simp only [StrictAncestor, Sym2.map_mk, Sym2.mem_iff, forall_eq_or_imp, forall_eq] at *
    rw [hne, contraction_reachable_iff G K hG hK he,
      contraction_reachable_iff G K hG hK he]

end ExactPath.OrderedPattern
