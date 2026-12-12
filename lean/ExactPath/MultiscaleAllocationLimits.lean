import ExactPath.MultiscaleAllocationAsymptotics

/-! From limiting positive major ratios to fixed even piece counts and the
uniform little-o remainder used by compound allocation. -/
namespace ExactPath.MultiscaleAllocation
open scoped BigOperators
open Filter Asymptotics

/-- Convergence of a normalized sequence supplies its exact little-o
remainder; eventual nonvanishing comes from divergence of the scale. -/
theorem remainder_of_ratio_limit (f X : ℕ → ℝ) (a : ℝ)
    (hX : Tendsto X atTop atTop)
    (hlim : Tendsto (fun t => f t/X t) atTop (nhds a)) :
    (fun t => f t-a*X t) =o[atTop] X := by
  have hn : ∀ᶠ t in atTop,X t≠0 :=
    (hX.eventually (eventually_gt_atTop 0)).mono (fun _ h => ne_of_gt h)
  apply (isLittleO_iff_tendsto' (hn.mono (fun _ h hz => (h hz).elim))).mpr
  have h := hlim.sub_const a
  simp only [sub_self] at h
  apply h.congr'
  filter_upwards [hn] with t ht
  field_simp

/-- Choose one fixed even piece-count vector from the limiting positive major
ratios. Actual group sizes then have coefficient at most one on epsilon X,
plus a single nonnegative little-o remainder. Seed smallness transfers from
the original major scale to X=major/K₀. -/
theorem exists_fixed_scale_parameters {m : ℕ}
    (S : ℕ → Fin m → ℕ) (major C : ℕ → ℝ) (v : Fin m → ℝ)
    (hv : ∀ g,0<v g) (hmajor : Tendsto major atTop atTop)
    (hlim : ∀ g,Tendsto (fun t => (S t g:ℝ)/major t) atTop (nhds (v g)))
    (hC : C =o[atTop] major) (B : ℕ) :
    ∃ K₀ : ℕ, B<K₀ ∧ ∃ k : Fin m → ℕ,
      (∀ g,3≤k g) ∧ (∀ g,Even (k g)) ∧
      (∀ g h,v g=v h → k g=k h) ∧
      ∃ name : Fin (∑ g,k g) → Fin m, Function.Surjective name ∧
        (∀ g,(∑ i,if name i=g then (1:ℝ) else 0)=(k g:ℝ)) ∧
        let X : ℕ → ℝ := fun t => major t/(K₀:ℝ)
        Tendsto X atTop atTop ∧ C =o[atTop] X ∧
        ∃ E : ℕ → ℝ, E =o[atTop] X ∧ (∀ t,0≤E t) ∧
          ∀ᶠ t in atTop,∀ g,
            |(S t g:ℝ)-(∑ i,if name i=g then (1:ℝ) else 0)*X t|≤epsilon m*X t+E t := by
  obtain ⟨K₀,hK,k,hk,heven,happrox,heq,name,hn,hcount⟩ :=
    exists_fixed_even_piece_counts v hv B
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
