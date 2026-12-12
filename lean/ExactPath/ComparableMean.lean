import ExactPath.BoundedNormalizedApproximation

namespace ExactPath
open scoped BigOperators

/-- Replacing the comparison scale by the exact weighted mean doubles at most
the sum of the coordinate errors. -/
theorem weighted_mean_error {ι : Type*} [Fintype ι]
    (S k : ι → ℝ) (X ε q : ℝ) (hq : 0<q)
    (hk : ∀ i,0≤k i) (hksum : ∑ i,k i=q)
    (herr : ∀ i,|S i-k i*X|≤ε) :
    let A := (∑ i,S i)/q
    q*|A-X|≤(Fintype.card ι:ℝ)*ε ∧
      (∑ i,|S i-k i*A|)≤2*(Fintype.card ι:ℝ)*ε := by
  classical
  dsimp only
  let A := (∑ i,S i)/q
  have hA : q*A=∑ i,S i := by dsimp [A]; field_simp
  have heq : q*(A-X)=∑ i,(S i-k i*X) := by
    rw [Finset.sum_sub_distrib,← Finset.sum_mul,hksum]
    nlinarith
  have hsum : (∑ i,|S i-k i*X|)≤(Fintype.card ι:ℝ)*ε := by
    calc
      _ ≤ ∑ _i : ι,ε := Finset.sum_le_sum (fun i _ => herr i)
      _ = _ := by simp
  have hmean : q*|A-X|≤(Fintype.card ι:ℝ)*ε := by
    calc
      _ = |q*(A-X)| := by rw [abs_mul,abs_of_pos hq]
      _ = |∑ i,(S i-k i*X)| := congrArg abs heq
      _ ≤ ∑ i,|S i-k i*X| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ _ := hsum
  refine ⟨hmean,?_⟩
  calc
    (∑ i,|S i-k i*A|) ≤ ∑ i,(|S i-k i*X|+k i*|A-X|) := by
      apply Finset.sum_le_sum
      intro i _
      calc
        _ = |(S i-k i*X)+k i*(X-A)| := by congr 1; ring
        _ ≤ |S i-k i*X|+|k i*(X-A)| := abs_add_le _ _
        _ = _ := by rw [abs_mul,abs_of_nonneg (hk i),abs_sub_comm X A]
    _ = (∑ i,|S i-k i*X|)+q*|A-X| := by
      rw [Finset.sum_add_distrib,← Finset.sum_mul,hksum]
    _ ≤ 2*(Fintype.card ι:ℝ)*ε := by linarith

/-- The exact average cannot be much smaller than the comparison scale. -/
theorem weighted_mean_lower {ι : Type*} [Fintype ι]
    (S k : ι → ℝ) (X ε q : ℝ) (hq : 0<q)
    (hk : ∀ i,0≤k i) (hksum : ∑ i,k i=q)
    (herr : ∀ i,|S i-k i*X|≤ε) :
    X-(Fintype.card ι:ℝ)*ε/q≤(∑ i,S i)/q := by
  have h := (weighted_mean_error S k X ε q hq hk hksum herr).1
  have h' := neg_abs_le ((∑ i,S i)/q-X)
  have hd : |(∑ i,S i)/q-X|≤(Fintype.card ι:ℝ)*ε/q :=
    (le_div_iff₀ hq).mpr (by nlinarith)
  linarith

end ExactPath
