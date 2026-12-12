import ExactPath.EulerLineCriterion
import ExactPath.EvenInsertionHistory

/-! The exact finite-line Euler criterion transported to actual path insertions. -/
namespace ExactPath.EvenInsertion.Core
universe u v
variable {V : Type u} {ι : Type v} {b : ℕ} [Fintype ι]

/-- Necessary and sufficient support/parity conditions for the specified actual
successive-insertion procedure. This is not a claim that failure prevents some
other graceful labeling of the final abstract graph. -/
theorem exists_complete_history_iff_support_multiplicity
    (C : Core b V) (hb : 0 < b) (parent : ι → V) :
    let q : ι → ℤ := fun i => EulerState.bin (b : ℤ) C.physical (C.rank (parent i))
    (∃ is z, C.CompleteHistory hb parent is z) ↔
      IsEmpty ι ∨
        (EulerState.ConsecutiveBins q ∧ (∃ i, q i = 0 ∨ q i = 1) ∧
          ((∀ v, Even (EulerState.multiplicity q v + EulerState.multiplicity q (v + 1))) ∨
            ∃ t, (0 : ℤ) ≠ t ∧ ∀ v,
              Odd (EulerState.multiplicity q v + EulerState.multiplicity q (v + 1)) ↔
                v = 0 ∨ v = t)) := by
  dsimp only
  have hn := EulerState.complete_history_iff_support_multiplicity
    (show (0 : ℤ) < b by omega) C.physical (fun i => C.rank (parent i))
  rw [← hn]
  apply exists_congr
  intro is
  apply exists_congr
  intro z
  exact C.complete_iff_numerical hb parent is z

/-- The explicit connectivity-and-degree test constructs the requested final
pendant-path tree, a genuine insertion history, and a graceful labeling.
The hypotheses concern only original request bins and their multiplicities. -/
theorem graph_of_support_multiplicity (C : Core b V) (hb : 0 < b) (parent : ι → V)
    (hcriterion :
      let q : ι → ℤ := fun i => EulerState.bin (b : ℤ) C.physical (C.rank (parent i))
      IsEmpty ι ∨
        (EulerState.ConsecutiveBins q ∧ (∃ i, q i = 0 ∨ q i = 1) ∧
          ((∀ v, Even (EulerState.multiplicity q v + EulerState.multiplicity q (v + 1))) ∨
            ∃ t, (0 : ℤ) ≠ t ∧ ∀ v,
              Odd (EulerState.multiplicity q v + EulerState.multiplicity q (v + 1)) ↔
                v = 0 ∨ v = t))) :
    (∃ is z, C.CompleteHistory hb parent is z) ∧
      (Pendant.graph C.graph parent (2 * b)).IsTree ∧
      Graceful (Pendant.graph C.graph parent (2 * b)) := by
  obtain ⟨is, z, H⟩ := (C.exists_complete_history_iff_support_multiplicity hb parent).2 hcriterion
  exact ⟨⟨is, z, H⟩, C.complete_graph hb parent H⟩

end ExactPath.EvenInsertion.Core
