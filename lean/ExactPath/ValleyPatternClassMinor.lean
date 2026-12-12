import ExactPath.ValleyPatternClass

/-! # A single inherited source pattern for all lengths on an actual minor -/
namespace ExactPath.ValleyPattern
open ComponentQuotient
universe u
variable {V : Type u} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
variable (P : LeafSpine G) (F : Set (Sym2 V)) (c : Component G F) (hT : G.IsTree)
attribute [local instance] Classical.propDecidable
variable [Fintype (Fiber G F c)] [Fintype (Component G (OrderedPattern.internalEdges G F c))]

 theorem LeafSpine.exists_minor (edge : ∃ a b, (componentGraph G F c).Adj a b) :
    ∃ R : LeafSpine (componentGraph G F c), ∀ weight : Sym2 V → ℝ,
      P.Admissible G hT weight →
      R.Admissible (componentGraph G F c) (componentGraph_isTree G F hT.isAcyclic c)
        (fun e => weight (e.map Subtype.val)) := by
  obtain ⟨R,hpos,hl,hr,hall⟩ := exists_minor_valley_spine_uniform G F c P.toSpine hT
    P.positive (P.left_degree G) (P.right_degree G) (P.degree_bound G) edge
  let Q : LeafSpine (componentGraph G F c) := {
    toSpine := R
    positive := hpos
    leftLeaf := by simpa only [Nat.card_eq_fintype_card,SimpleGraph.card_neighborSet_eq_degree] using hl
    rightLeaf := by simpa only [Nat.card_eq_fintype_card,SimpleGraph.card_neighborSet_eq_degree] using hr
    subcubic := by
      intro x
      simpa only [Nat.card_eq_fintype_card,SimpleGraph.card_neighborSet_eq_degree] using
        minor_degree_le_three G F c (P.degree_bound G) x }
  exact ⟨Q,fun weight ha => hall weight ha.1 ha.2⟩

end ExactPath.ValleyPattern
