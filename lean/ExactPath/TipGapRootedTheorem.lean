import ExactPath.TipGapSmallRooted
import ExactPath.TipGapTenLiteralBridge

namespace ExactPath.TipGap.Finite
universe u

/-- The sequential-only minimality bound is six, proved independently of the
union-of-rules lower bound. -/
theorem sequential_failure_size_at_least_six {V : Type u} [Fintype V]
    (G : SimpleGraph V) (r : V) (hG : G.IsTree) (h : ¬HasSequential G r) :
    6≤Nat.card V := by
  by_contra hsmall
  exact h (all_rooted_trees_below_six G r hG (by omega))

/-- Both insertion rules can fail only from ten vertices onward. -/
theorem union_failure_size_at_least_ten {V : Type u} [Fintype V]
    (G : SimpleGraph V) (r : V) (hG : G.IsTree)
    (hs : ¬HasSequential G r) (ha : ¬HasAdjacent G r) : 10≤Nat.card V := by
  by_contra hsmall
  exact (all_rooted_trees_through_nine G r hG (by omega)).elim hs ha

/-- The lower bound ten is attained by the literal previously certified source tree. -/
theorem ten_vertex_union_minimum :
    tenGraph.IsTree ∧ ¬HasSequential tenGraph 5 ∧ ¬HasAdjacent tenGraph 5 :=
  ⟨tenGraph_isTree,ten_no_literal_sequential,ten_no_literal_adjacent⟩

/-- Exactly seventeen rooted types are involved in the separate below-six
sequential-only witness check. -/
theorem sequential_small_representative_count : (∑ n : Fin 5, rootedCount n)=17 := by decide +kernel

end ExactPath.TipGap.Finite
