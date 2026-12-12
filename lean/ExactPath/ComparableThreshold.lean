import Mathlib.Tactic

namespace ExactPath

/-- Explicit constant closure in the comparable-subdivision reduction. The
mean/baseline lemmas supply `hW` and `hD`; no graph existence is asserted here. -/
theorem comparable_sufficient_inequality (m q Q X W D : ℝ)
    (hm : 2≤m) (hmq : m≤q) (hqQ : q≤Q)
    (hX : 1000000*(m+1)^2*Q^2<X)
    (hW : X/3≤W)
    (hD : D≤m*X/(2000*(m+1)^3)+3*q) :
    100*(q+1)^2+200*(m+1)^2*D≤W := by
  have hq : 2≤q := hm.trans hmq
  have hQ : 2≤Q := hq.trans hqQ
  have hA : 1≤(m+1)^2 := by nlinarith
  have hXpos : 0<X := by
    have : 0≤1000000*(m+1)^2*Q^2 := by positivity
    linarith
  have hcoeff : 200*(m+1)^2*(m*X/(2000*(m+1)^3))≤X/10 := by
    have he : 200*(m+1)^2*(m*X/(2000*(m+1)^3))=m*X/(10*(m+1)) := by
      field_simp
      <;> ring
    rw [he]
    apply (div_le_iff₀ (by linarith : 0<10*(m+1))).mpr
    nlinarith
  have hcost : 200*(m+1)^2*D≤X/10+600*(m+1)^2*q := by
    have hh := mul_le_mul_of_nonneg_left hD
      (show 0≤200*(m+1)^2 by positivity)
    nlinarith
  have hqplus : (q+1)^2≤4*Q^2 := by nlinarith
  have hqQsq : q≤Q^2 := by nlinarith
  have hfirst : 100*(q+1)^2≤400*(m+1)^2*Q^2 := by
    have hh := mul_le_mul_of_nonneg_right hA (show 0≤Q^2 by positivity)
    nlinarith
  have hsecond : 600*(m+1)^2*q≤600*(m+1)^2*Q^2 := by
    exact mul_le_mul_of_nonneg_left hqQsq (by positivity)
  have hrest : 100*(q+1)^2+600*(m+1)^2*q<X/1000 := by
    nlinarith
  linarith

end ExactPath
