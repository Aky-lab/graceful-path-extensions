import ExactPath.MultiscaleAllocationAsymptotics
import ExactPath.ComparableSizeCorrected

/-! Adapter from marked-compound parity allocation to the existing sparse
correction, preserving every selected seed parity. -/
namespace ExactPath.MultiscaleAllocation
open scoped BigOperators

/-- The compound reserve includes the path-only reserve needed for actual
positive corrected widths. The integer demands are the exact signed half-
discrepancies of the marked-compatible baseline. -/
theorem corrected_of_compound_reserve {m q : ℕ}
    (name : Fin q → Fin m) (H : ℕ) (p : Fin q → ℕ) (S : Fin m → ℕ)
    (C : ℝ) (hq : 0<q) (covers : Function.Surjective name) (hC : 0≤C)
    (hpar : ∀ g,(∑ i,if name i=g then p i else 0)%2=S g%2)
    (htotal : (∑ i,PieceBaseline.size H p i)=∑ g,S g)
    (hw : 100*((q:ℝ)+1)^2*(C+1)+200*((m:ℝ)+1)^2*
      (∑ g,|(deficit name H p S g:ℝ)|)≤(H/q:ℕ)) :
    Nonempty (CorrectedComparableBaseline name H p S (deficit name H p S)) := by
  have hbase : 100*((q:ℝ)+1)^2≤100*((q:ℝ)+1)^2*(C+1) := by
    nlinarith [sq_nonneg ((q:ℝ)+1)]
  apply exists_corrected_comparable_baseline hq name covers H p S _
    (deficit_exact name H p S hpar) (deficit_sum_zero name H p S hpar htotal)
  linarith

end ExactPath.MultiscaleAllocation
