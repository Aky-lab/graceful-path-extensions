import ExactPath.SmallLeafThreeFourCanonical

namespace ExactPath.SmallLeafThreeFourCanonicalTests
open SmallLeafThreeFour

example : Nonempty (GracefulLabeling
    (canonicalGraph ![2,2,3] (by decide) 2 2 (by decide) (by decide) true 0) 22) := by
  simpa [Fin.sum_univ_succ,SmallLeafDoubleJunction.order] using
    canonical_graceful ![2,2,3] (by decide) (by decide) (by decide)
      2 2 (by decide) (by decide) true 0

example : Nonempty (GracefulLabeling
    (canonicalGraph ![2,2,2] (by decide) 2 3 (by decide) (by decide) false 5) 28) := by
  simpa [Fin.sum_univ_succ,SmallLeafDoubleJunction.order] using
    canonical_graceful ![2,2,2] (by decide) (by decide) (by decide)
      2 3 (by decide) (by decide) false 5

#print axioms SmallLeafThreeFour.canonical_graceful
#print axioms SmallLeafThreeFour.canonical_tree

end ExactPath.SmallLeafThreeFourCanonicalTests
