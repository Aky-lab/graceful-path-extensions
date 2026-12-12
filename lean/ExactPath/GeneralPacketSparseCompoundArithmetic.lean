import ExactPath.GeneralPacketSparseCompoundGeometry
import ExactPath.ComparablePacketBudget

namespace ExactPath.QuotientPacket
open scoped BigOperators

/-- Exact even-tail size from the actual total and seed parity. -/
theorem sparse_compound_tail_exact (size seed : ℕ) (hle : seed≤size)
    (hparity : size%2=seed%2) : seed+2*((size-seed)/2)=size := by omega

/-- Seed imbalance costs at most one seed order in either band. -/
theorem sparse_compound_baseline_band (W l u seed s C : ℕ)
    (hl : W≤l ∧ l≤W+2) (hu : W≤u ∧ u≤W+2)
    (hseed : seed≤C) (hs : s≤seed) (hW : C≤W)
    (hparity : (l+u)%2=seed%2) :
    W-C≤s+(l+u-seed)/2 ∧ s+(l+u-seed)/2≤W+C+2 := by omega

/-- Both baseline and corrected tails change by the common signed band shift. -/
theorem sparse_compound_tail_change (l u l' u' seed : ℕ) (delta : ℤ)
    (hbase : seed≤l+u) (hnew : seed≤l'+u')
    (hl : (l':ℤ)=l+delta) (hu : (u':ℤ)=u+delta)
    (hparity : (l+u)%2=seed%2) :
    (((l'+u'-seed)/2:ℕ):ℤ)=((l+u-seed)/2:ℕ)+delta := by omega

/-- A fixed quotient permits seed orders to grow linearly within the reserve. -/
theorem sparse_compound_budget_reserve (q m C D W : ℕ) (hq : 0<q)
    (hlarge : 100*(q+1)^2*(C+1)+200*(m+1)^2*D≤W) :
    8*(6*q^2*(C+1)+16*(m+1)^2*D+(q+1)*C+C)+16≤W-C-2*D := by
  have hq' : q≤q^2 := Nat.le_self_pow (by omega) q
  have hm : 1≤(m+1)^2 := by
    have ht : 0<(m+1)^2 := by positivity
    omega
  have hd : D≤(m+1)^2*D := by nlinarith
  have hc : q*C≤q^2*C := Nat.mul_le_mul_right C hq'
  have hc' : C≤q^2*C := by nlinarith
  have hfull : 8*(6*q^2*(C+1)+16*(m+1)^2*D+(q+1)*C+C)+16+C+2*D≤W := by nlinarith
  omega

 theorem sparse_compound_reserve_of_real {m q : ℕ} (C W : ℕ) (d : Fin m → ℤ)
    (hlarge : 100*((q:ℝ)+1)^2*((C:ℝ)+1)+200*((m:ℝ)+1)^2*(∑j,|(d j:ℝ)|)≤W) :
    100*(q+1)^2*(C+1)+200*(m+1)^2*(∑j,(d j).natAbs)≤W := by
  have hd : (∑j,|(d j:ℝ)|)=((∑j,(d j).natAbs):ℝ) := by
    apply Finset.sum_congr rfl
    intro j hj
    rw [← Int.cast_abs]
    exact congrArg (fun z : ℤ => (z:ℝ)) (Int.natCast_natAbs (d j)).symm
  rw [hd] at hlarge
  exact_mod_cast hlarge

end ExactPath.QuotientPacket
