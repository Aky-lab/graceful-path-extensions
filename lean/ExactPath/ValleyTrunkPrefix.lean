import ExactPath.ValleyTrunkSource
import ExactPath.ValleyWeightedSpineCoordinates

namespace ExactPath.ValleyPattern
universe u

/-- The two independently used prefix-sum conventions are identical. -/
theorem intervalLength_eq_prefixAt {n : ℕ} (length : Fin n → ℕ) (i : Fin (n+1)) :
    intervalLength length 0 i.val=WeightedSpine.prefixAt length i := by
  simp [intervalLength,WeightedSpine.prefixAt,Finset.sum_filter]

/-- The complete physical spine is exactly the sum of its original edge
subdivision lengths. -/
theorem intervalLength_eq_sum {n : ℕ} (length : Fin n → ℕ) :
    intervalLength length 0 n=∑ e,length e := by
  simpa using (intervalLength_eq_prefixAt length (Fin.last n)).trans
    (WeightedSpine.prefixAt_last length)

/-- With no actual off-spine arms, the flat graph is the actual path with all
and only the physical spine vertices. -/
noncomputable def noArmsFlatIso (total : ℕ) (A : Type u) [IsEmpty A]
    (site side : A → ℕ) :
    flatSpineGraph total A site side ≃g SimpleGraph.pathGraph (total+1) := by
  let e : Fin (total+1) ≃ FlatSpineVertex total A side :=
    Equiv.ofBijective Sum.inl ⟨Sum.inl_injective,by
      intro x
      cases x with
      | inl i => exact ⟨i,rfl⟩
      | inr a => exact isEmptyElim a.1⟩
  exact (show SimpleGraph.pathGraph (total+1) ≃g flatSpineGraph total A site side from
    { toEquiv := e
      map_rel_iff' := by
        intro i j
        change (i.val+1=j.val ∨ j.val+1=i.val) ↔ _
        exact SimpleGraph.pathGraph_adj.symm }).symm

end ExactPath.ValleyPattern
