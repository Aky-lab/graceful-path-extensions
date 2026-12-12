import ExactPath.SmallLeafThreeFour

namespace ExactPath.SmallLeafThreeFourTests
open SmallLeafThreeFour

example : Nonempty (GracefulLabeling
    (nonsymmetricGraph 2 2 2 2 3 (by decide) (by decide) (by decide) true 0) 22) := by
  exact nonsymmetric 2 2 2 2 3 (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) true 0

example : Nonempty (GracefulLabeling
    (symmetricGraph 2 3 2 (by decide) (by decide) (by decide) false 5) 28) := by
  exact symmetric 2 3 2 (by decide) (by decide) (by decide) false 5

#print axioms SmallLeafZeroConnector.graceful_connector
#print axioms SmallLeafThreeFour.nonsymmetric
#print axioms SmallLeafThreeFour.symmetric
#print axioms SmallLeafThreeFour.nonsymmetric_tree
#print axioms SmallLeafThreeFour.symmetric_tree

end ExactPath.SmallLeafThreeFourTests
