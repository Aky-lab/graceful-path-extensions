import ExactPath.ComparablePacketIncidence
import ExactPath.RootedCostBudget

namespace ExactPath.ComparablePacketGeometry
open scoped BigOperators
open SparseSizeCorrection

/-- Every corrected band still has the common numerical reserve. -/
theorem corrected_band_lower_bound {m q : ℕ} {name : Fin q → Fin m}
    {H : ℕ} {p : Fin q → ℕ} {S : Fin m → ℕ} {d : Fin m → ℤ}
    (r : CorrectedComparableBaseline name H p S d) (i : Fin q) :
    H/q-2*(∑ j,(d j).natAbs)≤r.lower i ∧
    H/q-2*(∑ j,(d j).natAbs)≤r.upper i := by
  have he := r.lower_eq i
  have hb := (abs_le.mp (r.width_bound i.val)).1
  have hl : H/q≤PieceBaseline.lower H i := by simp [PieceBaseline.lower]
  have hd : (∑ j,|d j|)=((∑ j,(d j).natAbs):ℤ) := by simp
  rw [hd] at hb
  have hli : ((H/q:ℕ):ℤ)-2*((∑ j,(d j).natAbs):ℤ)≤(r.lower i:ℤ) := by
    have hcast : ((H/q:ℕ):ℤ)≤(PieceBaseline.lower H i:ℤ) := by exact_mod_cast hl
    omega
  have hcast : ((2*(∑ j,(d j).natAbs):ℕ):ℤ)=2*((∑ j,(d j).natAbs):ℤ) := by push_cast; rfl
  have hnat : H/q-2*(∑ j,(d j).natAbs)≤r.lower i := by omega
  exact ⟨hnat,hnat.trans (by have := r.band_difference i; omega)⟩

/-- The sufficient real inequality is exactly the natural reserve required
by the operational path-state propagation theorem. -/
theorem corrected_budget_reserve {m q : ℕ} {name : Fin q → Fin m}
    {H : ℕ} {p : Fin q → ℕ} {S : Fin m → ℕ} {d : Fin m → ℤ}
    (r : CorrectedComparableBaseline name H p S d)
    (hlarge : 100*((q:ℝ)+1)^2+200*((m:ℝ)+1)^2*(∑ j,|(d j:ℝ)|)≤(H/q:ℕ)) :
    8*(6*q^2+16*(m+1)^2*(∑ j,(d j).natAbs))+16≤
      H/q-2*(∑ j,(d j).natAbs) := by
  have hd : (∑ j,|(d j:ℝ)|)=((∑ j,(d j).natAbs):ℝ) := by
    apply Finset.sum_congr rfl
    intro j hj
    rw [← Int.cast_abs]
    exact congrArg (fun z : ℤ => (z:ℝ)) (Int.natCast_natAbs (d j)).symm
  rw [hd] at hlarge
  have hnat : 100*(q+1)^2+200*(m+1)^2*(∑ j,(d j).natAbs)≤H/q := by
    exact_mod_cast hlarge
  exact comparable_corrected_budget_reserve m q (H/q) _ hnat

end ExactPath.ComparablePacketGeometry
