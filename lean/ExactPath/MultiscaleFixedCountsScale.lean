import ExactPath.MultiscaleAllocationLimits

/-! # Keep the actual quotient's already chosen approximation counts -/
namespace ExactPath.MultiscaleAllocation
open Filter Asymptotics
open scoped BigOperators

/-- Convert fixed approximate counts to the common scale and remainder without
choosing a different count vector. Thus a topology-sensitive quotient labeling
and its parity choices are preserved throughout allocation. -/
theorem fixed_scale_parameters {m : ℕ}
    (S : ℕ → Fin m → ℕ) (major C : ℕ → ℝ) (v : Fin m → ℝ)
    (K : ℕ) (hK : 0<K) (k : Fin m → ℕ)
    (happrox : ∀ g,|(k g:ℝ)-(K:ℝ)*v g|≤epsilon m)
    (hmajor : Tendsto major atTop atTop)
    (hlim : ∀ g,Tendsto (fun t => (S t g:ℝ)/major t) atTop (nhds (v g)))
    (hC : C =o[atTop] major) :
    let X : ℕ → ℝ := fun t => major t/(K:ℝ)
    Tendsto X atTop atTop ∧ C =o[atTop] X ∧
      ∃ E : ℕ → ℝ,E =o[atTop] X ∧ (∀ t,0≤E t) ∧
        ∀ᶠ t in atTop,∀ g,|(S t g:ℝ)-(k g:ℝ)*X t|≤epsilon m*X t+E t := by
  have hKr : (0:ℝ)<K := by exact_mod_cast hK
  let X : ℕ → ℝ := fun t => major t/(K:ℝ)
  have hX : Tendsto X atTop atTop := hmajor.atTop_div_const hKr
  have hCX : C =o[atTop] X := by
    simpa only [X,div_eq_mul_inv,mul_comm] using hC.const_mul_right (inv_ne_zero hKr.ne')
  have hrem (g : Fin m) : (fun t => (S t g:ℝ)-(K:ℝ)*v g*X t) =o[atTop] X := by
    apply remainder_of_ratio_limit (fun t => (S t g:ℝ)) X ((K:ℝ)*v g) hX
    have h := (hlim g).const_mul (K:ℝ)
    convert h using 1
    funext t
    simp [X,div_eq_mul_inv,mul_comm,mul_left_comm,mul_assoc]
  obtain ⟨E,hE,hEnonneg,herr⟩ := common_group_remainder S X v K k happrox hrem
  refine ⟨hX,hCX,E,hE,hEnonneg,?_⟩
  filter_upwards [hX.eventually (eventually_ge_atTop 0)] with t ht
  exact herr t ht

end ExactPath.MultiscaleAllocation
