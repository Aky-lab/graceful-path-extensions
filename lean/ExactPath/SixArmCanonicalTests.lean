import ExactPath.SixArmTransportLongTheorem
import ExactPath.SixArmLongTests

namespace ExactPath.SixArmCanonicalTests

example : ∃ f : GracefulLabeling
    (SpiderCanonical.sixGraph (fun _ => 2) (by intro _; exact Nat.zero_lt_succ 1)) 23,
    (f.label (SpiderCanonical.sixHub (fun _ => 2) (by intro _; exact Nat.zero_lt_succ 1))).val=0 := by
  simpa using SixArmTransport.short_graceful_zero (fun _ => 2)
    (by intro i j hij; exact le_rfl) (by intro _; exact Nat.zero_lt_succ 1) (by decide)

/-- Boundary long cone with an equal ordinary triple. -/
example : Nonempty (GracefulLabeling
    (SpiderCanonical.sixGraph ![2,2,2,2,2,4] (by decide)) 27) := by
  simpa [Fin.sum_univ_succ] using
    (SixArmTransport.graceful_labeling ![2,2,2,2,2,4] (by decide) (by decide) (by decide)).2

/-- Equal shorter arms in the non-symmetric ordinary triple use central P9. -/
example : Nonempty (GracefulLabeling
    (SpiderCanonical.sixGraph ![2,2,2,2,3,4] (by decide)) 29) := by
  simpa [Fin.sum_univ_succ] using
    (SixArmTransport.graceful_labeling ![2,2,2,2,3,4] (by decide) (by decide) (by decide)).2

/-- Strictly increasing ordinary triple in the long cone. -/
example : Nonempty (GracefulLabeling
    (SpiderCanonical.sixGraph ![2,2,2,3,4,5] (by decide)) 35) := by
  simpa [Fin.sum_univ_succ] using
    (SixArmTransport.graceful_labeling ![2,2,2,3,4,5] (by decide) (by decide) (by decide)).2

#print axioms SixArmTransport.graceful_labeling
#print axioms SixArmTransport.graceful
#print axioms SixArmTransport.short_graceful_zero
#print axioms SixArmTransport.short_tree

end ExactPath.SixArmCanonicalTests
