import ExactPath.MultiscaleAllocationLimits

namespace ExactPath.MultiscaleAllocation
open scoped BigOperators
open Filter Asymptotics

/-- The same approximation with the stronger six-piece minimum needed for
actual long-arm balanced quotient constructions. -/
theorem exists_fixed_even_piece_counts_six {m : ℕ} (v : Fin m → ℝ)
    (hv : ∀ g,0<v g) (B : ℕ) :
    ∃ K₀ : ℕ, B<K₀ ∧ ∃ k : Fin m → ℕ,
      (∀ g,6≤k g) ∧ (∀ g,Even (k g)) ∧
      (∀ g,|(k g:ℝ)-(K₀:ℝ)*v g|<epsilon m) ∧
      (∀ g h,v g=v h → k g=k h) ∧
      ∃ name : Fin (∑ g,k g) → Fin m, Function.Surjective name ∧
        ∀ g,(∑ i,if name i=g then (1:ℝ) else 0)=(k g:ℝ) := by
  obtain ⟨K₀,hK,k,hk,heven,happrox,heq⟩ :=
    exists_large_simultaneous_even_approximation v hv (epsilon m) (epsilon_pos m) B 6
  obtain ⟨name,hn,hcount⟩ := exists_piece_group_map k (fun g => by have := hk g; omega)
  exact ⟨K₀,hK,k,hk,heven,happrox,heq,name,hn,hcount⟩

/-- Actual group totals admit fixed even counts at least six, with all the
same uniform little-o and equal-ratio conclusions as the basic parameter lemma. -/
theorem exists_fixed_scale_parameters_six {m : ℕ}
    (S : ℕ → Fin m → ℕ) (major C : ℕ → ℝ) (v : Fin m → ℝ)
    (hv : ∀ g,0<v g) (hmajor : Tendsto major atTop atTop)
    (hlim : ∀ g,Tendsto (fun t => (S t g:ℝ)/major t) atTop (nhds (v g)))
    (hC : C =o[atTop] major) (B : ℕ) :
    ∃ K₀ : ℕ, B<K₀ ∧ ∃ k : Fin m → ℕ,
      (∀ g,6≤k g) ∧ (∀ g,Even (k g)) ∧
      (∀ g h,v g=v h → k g=k h) ∧
      ∃ name : Fin (∑ g,k g) → Fin m, Function.Surjective name ∧
        (∀ g,(∑ i,if name i=g then (1:ℝ) else 0)=(k g:ℝ)) ∧
        let X : ℕ → ℝ := fun t => major t/(K₀:ℝ)
        Tendsto X atTop atTop ∧ C =o[atTop] X ∧
        ∃ E : ℕ → ℝ, E =o[atTop] X ∧ (∀ t,0≤E t) ∧
          ∀ᶠ t in atTop,∀ g,
            |(S t g:ℝ)-(∑ i,if name i=g then (1:ℝ) else 0)*X t|≤epsilon m*X t+E t := by
  obtain ⟨K₀,hK,k,hk,heven,happrox,heq,name,hn,hcount⟩ :=
    exists_fixed_even_piece_counts_six v hv B
  have hKpos : 0<K₀ := by omega
  have hKr : (0:ℝ)<K₀ := by exact_mod_cast hKpos
  let X : ℕ → ℝ := fun t => major t/(K₀:ℝ)
  have hX : Tendsto X atTop atTop := hmajor.atTop_div_const hKr
  have hCX : C =o[atTop] X := by
    simpa only [X,div_eq_mul_inv,mul_comm] using hC.const_mul_right (inv_ne_zero hKr.ne')
  have hrem (g : Fin m) : (fun t => (S t g:ℝ)-(K₀:ℝ)*v g*X t) =o[atTop] X := by
    apply remainder_of_ratio_limit (fun t => (S t g:ℝ)) X ((K₀:ℝ)*v g) hX
    have h := (hlim g).const_mul (K₀:ℝ)
    convert h using 1
    funext t
    simp [X,div_eq_mul_inv,mul_comm,mul_left_comm,mul_assoc]
  obtain ⟨E,hE,hEnonneg,herr⟩ :=
    common_group_remainder S X v K₀ k (fun g => (happrox g).le) hrem
  refine ⟨K₀,hK,k,hk,heven,heq,name,hn,hcount,hX,hCX,E,hE,hEnonneg,?_⟩
  filter_upwards [hX.eventually (eventually_ge_atTop 0)] with t ht
  intro g
  rw [hcount]
  exact herr t ht g


end ExactPath.MultiscaleAllocation
