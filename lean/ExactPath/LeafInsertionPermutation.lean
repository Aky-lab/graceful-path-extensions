import ExactPath.LeafInsertionHistoryEquivalence

namespace ExactPath.LeafInsertion

/-- Rearranging edge-list entries leaves the actual rank graph unchanged. -/
theorem graph_eq_of_perm {n : Nat} {es fs : Order} (h : es.Perm fs) :
    graph n es = graph n fs := by
  ext a b
  exact adj_of_mem_iff (fun _ => h.mem_iff) a.val b.val

/-- In particular, sorting the output cannot change its treehood or the
actual graceful identity-rank labeling. -/
theorem Reachable.perm_graceful_tree {n : Nat} {es fs : Order}
    (h : Reachable (n+1) es) (hp : es.Perm fs) :
    (graph (n+1) fs).IsTree ∧ IsGracefulOrder (graph (n+1) fs) (Equiv.refl _) := by
  rw [← graph_eq_of_perm hp]
  exact h.graceful_tree

#print axioms Reachable.perm_graceful_tree
end ExactPath.LeafInsertion
