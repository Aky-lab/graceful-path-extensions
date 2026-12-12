import ExactPath.OrderedBranchSourceEmbedding
import ExactPath.OrderedBranchSubdivisionPaths

namespace ExactPath

private def branchStep (w p : ℕ) (h : 0<w) : OrderedBranchStep := ⟨w,h,p⟩

/-- Two siblings below the central edge, and two distinct branches at the
left root. The second right sibling excludes its central ancestor's width. -/
example : ∃ F : AlphaLabeling
    (orderedBranchTree 5 (by omega)
      [branchStep 1 0 (by omega), branchStep 2 1 (by omega)]
      [branchStep 1 0 (by omega), branchStep 2 1 (by omega)]).graph 21,
    F.cut = 11 := by
  apply orderedBranch_ancestor_balanced_alpha
  · norm_num [OrderedBranchHistory.admissible, OrderedBranchHistory.nonancestors, OrderedBranchHistory.attach, orderedBranchRightHistory, orderedBranchLeftHistory, branchStep, List.filterMap]
  · norm_num [OrderedBranchHistory.admissible, OrderedBranchHistory.nonancestors, OrderedBranchHistory.attach, orderedBranchRightHistory, orderedBranchLeftHistory, branchStep, List.filterMap]

/-- An ancestral chain of width one needs no growing lower bound. -/
example : ∃ F : AlphaLabeling
    (orderedBranchTree 1 (by omega)
      [branchStep 1 0 (by omega), branchStep 1 0 (by omega), branchStep 1 0 (by omega)]
      []).graph 7, F.cut = 4 := by
  apply orderedBranch_ancestor_balanced_alpha
  · norm_num [OrderedBranchHistory.admissible, OrderedBranchHistory.nonancestors, OrderedBranchHistory.attach, orderedBranchRightHistory, orderedBranchLeftHistory, branchStep, List.filterMap]
  · trivial

/-- A second right root branch counts the central edge as a nonancestor. -/
example : ∃ F : AlphaLabeling
    (orderedBranchTree 2 (by omega) [branchStep 3 1 (by omega)] []).graph 9,
    F.cut = 5 := by
  apply orderedBranch_ancestor_balanced_alpha
  · norm_num [OrderedBranchHistory.admissible, OrderedBranchHistory.nonancestors, OrderedBranchHistory.attach, orderedBranchRightHistory, orderedBranchLeftHistory, branchStep, List.filterMap]
  · trivial

#print axioms orderedBranch_ancestor_balanced_alpha
#print axioms orderedBranchTree_isTree
#print axioms orderedBranchEdgeEmbedding
#print axioms orderedBranchNamed_balanced_alpha
#print axioms orderedBranchConventional_balanced_alpha
#print axioms orderedBranchUnitGraphIso
#print axioms OrderedBranchPacketData.edgePathHom
#print axioms OrderedBranchPacketData.SourceEmbedding.attach

end ExactPath
