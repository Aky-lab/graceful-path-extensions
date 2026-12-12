import ExactPath.RestrictedJoinGraphSemantics

namespace ExactPath.RestrictedStar
open Vertex

example : (S 4).IsTree ∧ Graceful (S 4) ∧ ¬RestrictedConstructible (S 4) :=
  graceful_but_not_constructible 4 (by decide)

example : ¬RestrictedConstructible (graph 4 100) := not_constructible 4 100 (by decide)

example : (order 4 (middle 0)).val = 2 := rfl
example : (order 4 (middle 3)).val = 8 := rfl
example : (order 4 (tip 0)).val = 7 := rfl
example : (order 4 (tip 3)).val = 1 := rfl

example (f : GracefulLabeling (graph 3 100) 106)
    (hc : (f.label center).val = 0) : ¬RestrictedJoin (graph 3 100) f :=
  center_zero_not_constructible (by decide) f hc

end ExactPath.RestrictedStar
