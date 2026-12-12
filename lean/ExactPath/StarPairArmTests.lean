import ExactPath.StarPairArms

namespace ExactPath.StarPairArm

-- All requests may be absent.
example : (graph (fun _ : Fin 3 => 0)).IsTree ∧
    Graceful (graph (fun _ : Fin 3 => 0)) :=
  graceful_zero (by simp)

-- An unused leaf witnesses the hypothesis, even when every used leaf is odd.
example : (graph ![0, 3, 5]).IsTree ∧ Graceful (graph ![0, 3, 5]) := by
  exact graceful_of_unused_leaf (by simp) _ (0 : Fin 3) (by simp)

-- Arbitrary even and odd positive blocks are allowed together with zeros.
example : Nonempty (GracefulLabeling (graph ![0, 3, 4]) 17) := by
  have h := graceful_labeling_exact (L := Fin 3) (by simp) ![0, 3, 4]
    ⟨0, by simp⟩
  simpa [Fin.sum_univ_succ] using h

-- A positive even witness, with no unused leaf, also works.
example : (graph ![2, 3, 5]).IsTree ∧ Graceful (graph ![2, 3, 5]) := by
  exact graceful (by simp) _ ⟨(0 : Fin 3), by exact ⟨1, rfl⟩⟩

end ExactPath.StarPairArm
