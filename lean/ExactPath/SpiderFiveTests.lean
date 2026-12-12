import ExactPath.SpiderFiveCanonical
import ExactPath.SpiderFiveEvenTriple

namespace ExactPath.SpiderFive.Tests
open scoped BigOperators

example : Nonempty (GracefulLabeling
    (canonicalGraph (![2,2,2,2,2]) (by intro i; fin_cases i <;> decide)) 19) := by
  have h := canonical_graceful (![2,2,2,2,2])
    (by intro i; fin_cases i <;> decide) (by decide) (by decide)
  simpa [Fin.sum_univ_succ] using h

/-- Equal shorter arms with a longer third arm enter the nonsymmetric proof. -/
example : Nonempty (GracefulLabeling
    (canonicalGraph (![2,7,2,2,3]) (by intro i; fin_cases i <;> decide)) 31) := by
  have h := canonical_graceful (![2,7,2,2,3])
    (by intro i; fin_cases i <;> decide) (by decide) (by decide)
  simpa [Fin.sum_univ_succ] using h

/-- The first two half-widths need not be sorted relative to the others. -/
example : Nonempty (GracefulLabeling
    (canonicalGraph (![9,2,3,5,7]) (by intro i; fin_cases i <;> decide)) 51) := by
  have h := canonical_graceful (![9,2,3,5,7])
    (by intro i; fin_cases i <;> decide) (by decide) (by decide)
  simpa [Fin.sum_univ_succ] using h

example : ∃ f : GracefulLabeling
    (EvenTripleCanonical.graph (fun _ => 1) (fun _ => show 0<1 by decide)) 6,
      (f.label (EvenTripleCanonical.hub (fun _ => 1) (fun _ => show 0<1 by decide))).val=0 :=
  EvenTripleCanonical.graceful_zero_equal 1 (by decide)

#print axioms canonical_graceful_tree
#print axioms EvenTripleCanonical.graceful_zero

end ExactPath.SpiderFive.Tests
