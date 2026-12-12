import ExactPath.PathEndpointExact

namespace ExactPath.QuotientPacket

example : ∃ F : PathState 6 (by decide) true, F.coord false=1 :=
  PathState.realize_exact 6 1 (by decide) true false (by norm_num [AllowedPathEndpoint])

example : ∃ F : PathState 1 (by decide) false, F.coord true=0 :=
  PathState.realize_exact 1 0 (by decide) false true (by norm_num [AllowedPathEndpoint])

example : ¬∃ F : PathState 5 (by decide) true,F.coord false=1 := by
  rw [PathState.realize_iff]
  norm_num [AllowedPathEndpoint]

#print axioms PathState.realize_iff
#print axioms path_first_physical_iff
#print axioms even_path_physical_endpoint_eq
#print axioms odd_path_physical_endpoint_sum

end ExactPath.QuotientPacket
