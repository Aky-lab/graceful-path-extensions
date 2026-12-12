import ExactPath.SixArmLongCone
import ExactPath.SpiderAmalgamationAdj

namespace ExactPath

/-- The smallest central even-arm case needed by the six-arm lemma. -/
example : ∃ f : AlphaLabeling (SimpleGraph.pathGraph 9) 8,
    f.cut=5 ∧ (f.label (4 : Fin 9)).val=0 := PathZero.odd_central 2 (by decide)

/-- The isolated width-three witness is included, rather than excluded. -/
example : ∃ f : AlphaLabeling (SimpleGraph.pathGraph 13) 12,
    f.cut=7 ∧ (f.label (6 : Fin 13)).val=0 := PathZero.odd_central 3 (by decide)

/-- Three equal legs are a separate construction, valid even at length two. -/
example : ∃ f : GracefulLabeling (SpiderEvenSymmetric.graph 1 (by decide)) 6,
    (f.label (SpiderEvenSymmetric.hub 1)).val=0 :=
  SpiderEvenSymmetric.graceful_zero 1 (by decide)

#print axioms PathZero.odd_central
#print axioms PathZero.even_arms
#print axioms SpiderEvenTriple.graceful_zero_nonsymmetric
#print axioms SpiderEvenSymmetric.graceful_zero
#print axioms SpiderAmalgamation.zeroLabeling
#print axioms SpiderAmalgamation.zeroLabeling_isTree
#print axioms SixArmLongCone.nonsymmetric
#print axioms SixArmLongCone.symmetric

end ExactPath
