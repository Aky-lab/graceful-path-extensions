import ExactPath.BoundedNormalizedApproximation
import ExactPath.ComparableThreshold

namespace ExactPath
open scoped BigOperators

def comparableGrid (m : ℕ) : ℕ := 2000*(m+1)^3
noncomputable def comparableInitialDenominator (R : ℝ) : ℕ := ⌈2*R⌉₊
noncomputable def comparableDenominatorBound (m : ℕ) (R : ℝ) : ℕ :=
  comparableInitialDenominator R*(comparableGrid m)^(m-1)
noncomputable def comparableQuotientBound (m : ℕ) (R : ℝ) : ℕ :=
  m*(comparableDenominatorBound m R+1)
noncomputable def comparableSizeBound (m : ℕ) (R : ℝ) : ℕ :=
  1000000*(m+1)^2*(comparableQuotientBound m R)^3

/-- The paper's explicit bounded-ratio parameter choice, with a maximum
coordinate held exact. The inequalities concern the original group sizes. -/
theorem comparable_normalized_parameters {m : ℕ} (hm : 2≤m)
    (R S : ℝ) (hR : 1≤R) (s : Fin m → ℝ) (a : Fin m)
    (ha : s a=S) (hlo : ∀ i,S/R≤s i) (hhi : ∀ i,s i≤S)
    (hS : (comparableSizeBound m R:ℝ)<S) :
    ∃ K : ℕ, comparableInitialDenominator R≤K ∧
      K≤comparableDenominatorBound m R ∧ ∃ k : Fin m → ℕ,
      k a=K ∧ (∀ i,0<k i) ∧
      m≤∑ i,k i ∧ (∑ i,k i)≤comparableQuotientBound m R ∧
      (∀ i,|s i-(k i:ℝ)*(S/K)|<(S/K)/(comparableGrid m:ℝ)) ∧
      1000000*(m+1:ℝ)^2*(comparableQuotientBound m R:ℝ)^2<S/K := by
  have hSpos : 0<S := lt_of_le_of_lt (Nat.cast_nonneg _) hS
  have hRpos : 0<R := by linarith
  have hgrid : 0<comparableGrid m := by unfold comparableGrid; positivity
  have hceil : 2*R≤(comparableInitialDenominator R:ℝ) := by
    exact Nat.le_ceil _
  have hinit : 0<comparableInitialDenominator R := by
    have hh : (0:ℝ)<comparableInitialDenominator R := by linarith
    exact_mod_cast hh
  have hvlo : ∀ i,2≤(comparableInitialDenominator R:ℝ)*(s i/S) := by
    intro i
    have hs : 0<s i := lt_of_lt_of_le (div_pos hSpos hRpos) (hlo i)
    have hsi := (div_le_iff₀ hRpos).mp (hlo i)
    have hh : 2*S≤(comparableInitialDenominator R:ℝ)*s i := by nlinarith
    simpa only [mul_div_assoc] using (le_div_iff₀ hSpos).mpr hh
  have hvhi : ∀ i,s i/S≤1 := fun i => (div_le_one hSpos).mpr (hhi i)
  obtain ⟨K,hKlo,hKhi,k,hka,hkpos,_,hkerr,hq⟩ :=
    exists_bounded_normalized_approximation (fun i : Fin m => s i/S) a
      (comparableGrid m) (comparableInitialDenominator R) hgrid hinit
      (by dsimp only; rw [ha]; exact div_self hSpos.ne') hvlo hvhi
  simp only [Fintype.card_fin] at hKhi hq
  change K≤comparableDenominatorBound m R at hKhi
  change (∑ i,k i)≤comparableQuotientBound m R at hq
  have hKpos : 0<K := lt_of_lt_of_le hinit hKlo
  have hKreal : (0:ℝ)<K := by exact_mod_cast hKpos
  have hKQ : K≤comparableQuotientBound m R := by
    unfold comparableQuotientBound
    have hh := Nat.le_mul_of_pos_left (comparableDenominatorBound m R+1)
      (show 0<m by omega)
    omega
  have hqlo : m≤∑ i,k i := by
    calc
      m = ∑ _i : Fin m,1 := by simp
      _ ≤ ∑ i,k i := Finset.sum_le_sum (fun i _ => hkpos i)
  refine ⟨K,hKlo,hKhi,k,hka,hkpos,hqlo,hq,?_,?_⟩
  · intro i
    have he : |s i-(k i:ℝ)*(S/K)|=(S/K)*|(k i:ℝ)-(K:ℝ)*(s i/S)| := by
      have hh : s i-(k i:ℝ)*(S/K) = -(S/K)*((k i:ℝ)-(K:ℝ)*(s i/S)) := by
        field_simp
        <;> ring
      rw [hh,abs_mul,abs_neg,abs_of_pos (div_pos hSpos hKreal)]
    rw [he]
    simpa only [mul_one_div] using
      mul_lt_mul_of_pos_left (hkerr i) (div_pos hSpos hKreal)
  · apply (lt_div_iff₀ hKreal).mpr
    have hKQreal : (K:ℝ)≤comparableQuotientBound m R := by exact_mod_cast hKQ
    have hB : (comparableSizeBound m R:ℝ)=
        1000000*(m+1:ℝ)^2*(comparableQuotientBound m R:ℝ)^3 := by
      simp [comparableSizeBound]
    rw [hB] at hS
    have hh := mul_le_mul_of_nonneg_left hKQreal
      (show 0≤1000000*(m+1:ℝ)^2*(comparableQuotientBound m R:ℝ)^2 by positivity)
    nlinarith

end ExactPath
