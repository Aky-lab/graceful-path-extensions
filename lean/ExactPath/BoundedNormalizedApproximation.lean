import ExactPath.BoundedApproximation

namespace ExactPath
open scoped BigOperators

/-- The finite reduction's maximum coordinate is exact, so only `m-1`
coordinates consume pigeonhole dimensions. All piece counts are positive. -/
theorem exists_bounded_normalized_approximation {ι : Type*} [Fintype ι]
    (v : ι → ℝ) (a : ι) (H K₀ : ℕ) (hH : 0<H) (hK : 0<K₀)
    (ha : v a=1) (hlo : ∀ i,2≤(K₀:ℝ)*v i) (hhi : ∀ i,v i≤1) :
    ∃ K : ℕ, K₀≤K ∧ K≤K₀*H^(Fintype.card ι-1) ∧ ∃ k : ι → ℕ,
      k a=K ∧ (∀ i,0<k i) ∧ (∀ i,k i≤K+1) ∧
      (∀ i,|(k i:ℝ)-(K:ℝ)*v i|<1/(H:ℝ)) ∧
      (∑ i,k i)≤Fintype.card ι*(K₀*H^(Fintype.card ι-1)+1) := by
  classical
  have hcard : Fintype.card {i : ι // i≠a}=Fintype.card ι-1 := by
    simpa using Fintype.card_subtype_compl (fun i : ι => i=a)
  obtain ⟨K,hKlo,hKhi,z,hz,_⟩ := exists_bounded_simultaneous_int_approximation
    (fun i : {i : ι // i≠a} => v i.val) H K₀ hH hK
  rw [hcard] at hKhi
  have hH' : (1:ℝ)≤H := by exact_mod_cast hH
  have herr : 1/(H:ℝ)≤1 := by apply (div_le_one (by positivity)).mpr; exact hH'
  have hv : ∀ i,0≤v i := by
    intro i
    have hh := hlo i
    have hK' : (0:ℝ)<K₀ := by exact_mod_cast hK
    nlinarith
  have hpos (i : {i : ι // i≠a}) : 0≤z i := by
    have hh := (abs_lt.mp (hz i)).1
    have hl : (2:ℝ)≤(K:ℝ)*v i.val :=
      le_trans (hlo i.val) (mul_le_mul_of_nonneg_right (by exact_mod_cast hKlo) (hv i.val))
    have hz' : (0:ℝ)≤(z i:ℝ) := by linarith
    exact_mod_cast hz'
  let k : ι → ℕ := fun i => if hi : i=a then K else (z ⟨i,hi⟩).toNat
  have hkcast (i : {i : ι // i≠a}) : ((z i).toNat:ℝ)=(z i:ℝ) := by
    exact_mod_cast Int.toNat_of_nonneg (hpos i)
  have hkerr (i : ι) : |(k i:ℝ)-(K:ℝ)*v i|<1/(H:ℝ) := by
    by_cases hi : i=a
    · subst i
      simp only [k,dif_pos rfl,ha,mul_one,sub_self,abs_zero]
      positivity
    · simpa only [k,dif_neg hi,hkcast] using hz ⟨i,hi⟩
  have hkpos (i : ι) : 0<k i := by
    have he := (abs_lt.mp (hkerr i)).1
    have hl : (2:ℝ)≤(K:ℝ)*v i :=
      le_trans (hlo i) (mul_le_mul_of_nonneg_right (by exact_mod_cast hKlo) (hv i))
    have hh : (0:ℝ)<k i := by linarith
    exact_mod_cast hh
  have hkle (i : ι) : k i≤K+1 := by
    have he := (abs_lt.mp (hkerr i)).2
    have hu : (K:ℝ)*v i≤K := by nlinarith [Nat.cast_nonneg (α:=ℝ) K,hhi i]
    have hh : (k i:ℝ)≤(K:ℝ)+1 := by linarith
    exact_mod_cast hh
  refine ⟨K,hKlo,hKhi,k,by simp [k],hkpos,hkle,hkerr,?_⟩
  calc
    (∑ i,k i)≤∑ _i : ι,(K₀*H^(Fintype.card ι-1)+1) := by
      apply Finset.sum_le_sum
      intro i _
      have := hkle i
      omega
    _=Fintype.card ι*(K₀*H^(Fintype.card ι-1)+1) := by simp

end ExactPath
