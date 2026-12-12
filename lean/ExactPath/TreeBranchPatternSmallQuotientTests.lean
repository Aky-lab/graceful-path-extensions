import ExactPath.TreeBranchPatternSmallQuotientAssembly

namespace ExactPath.TreeBranchPattern

/-- The peripheral counts need not arrive sorted, and central ties are allowed. -/
example : ∃ t,Nonempty (GracefulLabeling
    (SpiderCanonical.graph ![6,10,8,12,6,14] (by decide)) t) := by
  exact six_even_packets_graceful ![6,10,8,12,6,14] (by decide) (by decide) (by decide)

end ExactPath.TreeBranchPattern

#print axioms ExactPath.TreeBranchPattern.six_leaf_six_edge_star
#print axioms ExactPath.TreeBranchPattern.small_source_graceful_center
#print axioms ExactPath.TreeBranchPattern.six_even_packets_graceful
#print axioms ExactPath.TreeBranchPattern.rootedStarIso
#print axioms ExactPath.PacketContraction.treeQuotient_six_star_graceful
#print axioms ExactPath.TreeBranchPattern.exists_fixed_even_quotient_counts_min
#print axioms ExactPath.TreeBranchPattern.small_source_quotient_with_approximation
