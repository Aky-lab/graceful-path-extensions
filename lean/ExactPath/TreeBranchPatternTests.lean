import ExactPath.TreeBranchPatternThreeFour

namespace ExactPath.TreeBranchPattern

/-- A literal eight-vertex path is classified without supplying an isomorphism. -/
example : ∃ n : ℕ, 0 < n ∧ Nonempty (SimpleGraph.pathGraph n ≃g SimpleGraph.pathGraph 8) := by
  letI : DecidableRel (SimpleGraph.pathGraph 8).Adj := fun x y =>
    decidable_of_iff (x.val + 1 = y.val ∨ y.val + 1 = x.val) SimpleGraph.pathGraph_adj.symm
  apply exists_pathGraph_iso_of_degree_le_two (SimpleGraph.pathGraph 8)
    (pathGraph_isTree 8 (by decide))
  intro v
  fin_cases v <;> decide

/-- Contracting every edge really gives zero degree-one leaves, including the
singleton convention used by the monotonicity theorem. -/
example : Nat.card (Leaves (ComponentQuotient.quotient (SimpleGraph.pathGraph 8) ∅)) = 0 := by
  haveI : IsEmpty (Leaves (ComponentQuotient.quotient (SimpleGraph.pathGraph 8) ∅)) := by
    constructor
    rintro ⟨v,w,hw,_⟩
    simp [ComponentQuotient.quotient] at hw
  simp

/-- The singleton tree also has an honest path graph isomorphism. -/
example : ∃ n : ℕ, 0 < n ∧ Nonempty (SimpleGraph.pathGraph n ≃g (⊥ : SimpleGraph (Fin 1))) := by
  exact exists_pathGraph_iso_of_degree_le_two _ SimpleGraph.IsTree.of_subsingleton (fun _ => by simp)

end ExactPath.TreeBranchPattern

#print axioms ExactPath.TreeBranchPattern.quotient_card_leaves_le
#print axioms ExactPath.TreeBranchPattern.connected_subgraph_card_leaves_le
#print axioms ExactPath.TreeBranchPattern.singleJunctionSpiderIso
#print axioms ExactPath.TreeBranchPattern.exists_canonical_single_junction_hub_iso
#print axioms ExactPath.TreeBranchPattern.spineConnectorIso
#print axioms ExactPath.TreeBranchPattern.four_leaf_graph_classification
#print axioms ExactPath.TreeBranchPattern.five_leaf_six_edge_graph_classification
