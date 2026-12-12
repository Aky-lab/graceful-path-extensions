import ExactPath.IntervalExperimentReachability
import Mathlib.Data.List.NodupEquivFin

namespace ExactPath.IntervalExperiment

/-- The exact output set has no repeated literal representative. -/
theorem orders_nodup (n : ℕ) : (orders n).Nodup := by
  cases n with
  | zero => simp [orders_zero]
  | succ n =>
    by_cases hn : n=0
    · subst n; simp [orders_one]
    · rw [orders_succ n (by omega)]
      exact (Std.TreeSet.distinct_toList (t:=grow orders (n+1))).imp
        (fun h he => h (by subst he; exact Std.ReflCmp.compare_self))

/-- The finite cardinality is that of the literal set of reachable normalized
edge tuples, not merely the length of a supplied certificate list. -/
theorem reachable_card (n : ℕ) :
    Nat.card { es : Order // Reachable n es } = (orders n).length := by
  let e : Fin (orders n).length ≃ { es : Order // Reachable n es } :=
    (List.Nodup.getEquiv (orders n) (orders_nodup n)).trans
      (Equiv.subtypeEquivRight (fun es => mem_orders_iff n es))
  simpa only [Nat.card_fin] using (Nat.card_congr e).symm

end ExactPath.IntervalExperiment
