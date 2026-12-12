import ExactPath.OrderedSchedulingRootSearch

/-! # Kernel-checked executable actual-tree examples -/
namespace ExactPath.OrderedPattern.Scheduling.Examples

/-- The actual two-vertex one-edge tree, encoded at either possible root. -/
def edgeEncoding (r : Fin 2) : RootedEdgeEncoding (⊤ : SimpleGraph (Fin 2)) r where
  parent := fun _ => r
  rank := fun v => if v = r then 0 else 1
  rank_injective := by
    intro v w h
    fin_cases r <;> fin_cases v <;> fin_cases w <;> simp_all
  root_rank := by simp
  parent_root := rfl
  parent_lt := by intro v hv; simp [hv]
  adj_iff := by
    intro v w
    fin_cases r <;> fin_cases v <;> fin_cases w <;> simp

/-- Rational relative margins are accepted for the single actual edge. -/
example : targetMarginCheck edgeEncoding (fun _ => 1) 1 = true := by decide +kernel

/-- The strict natural packet-width search likewise accepts it. -/
example : targetPacketCheck edgeEncoding (fun _ => 1) = true := by decide +kernel

/-- A zero-width single edge has no strict feasible order. -/
example : targetPacketCheck edgeEncoding (fun _ => 0) = false := by decide +kernel

end ExactPath.OrderedPattern.Scheduling.Examples
