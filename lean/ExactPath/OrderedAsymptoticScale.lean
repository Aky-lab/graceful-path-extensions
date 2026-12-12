import ExactPath.OrderedBranchApproximation
import ExactPath.FourLeafPatternAllocation

/-! # One ordered simultaneous scale controls every exact piece naming -/
namespace ExactPath.OrderedPattern
open Filter Asymptotics MultiscaleAllocation
open scoped BigOperators

 theorem exists_ordered_scale_for_every_name {m : ℕ}
    (S : ℕ → Fin m → ℕ) (major : ℕ → ℝ) (C : ℕ → ℕ) (v : Fin m → ℝ)
    (hv : ∀g,0<v g) (earlier : Fin m → Finset (Fin m))
    (hgap : ∀g,∑f∈earlier g,v f<v g)
    (hmajor : Tendsto major atTop atTop)
    (hlim : ∀g,Tendsto (fun t => (S t g:ℝ)/major t) atTop (nhds (v g)))
    (hC : (fun t => (C t:ℝ)) =o[atTop] major) :
    ∃k : Fin m → ℕ,(∀g,8≤k g) ∧ (∀g,k g%2=0) ∧
      (∀g,∑f∈earlier g,k f/2<k g/2) ∧
      ∃X E : ℕ → ℝ,Tendsto X atTop atTop ∧
        (fun t => (C t:ℝ)) =o[atTop] X ∧ E =o[atTop] X ∧
        ∀(q : ℕ) (name : Fin q → Fin m),
          (∀g,(∑j,if name j=g then (1:ℕ) else 0)=k g) →
          ∀ᶠ t in atTop,∀g,
            |(S t g:ℝ)-(∑j,if name j=g then (1:ℝ) else 0)*X t|≤epsilon m*X t+E t := by
  obtain ⟨K,hK,k,hk,heven,happrox,_,_,hhalf⟩ :=
    exists_large_even_approximation_preserving_earlier_sums v hv earlier hgap
      (epsilon m) (epsilon_pos m) 0
  have hKr : (0:ℝ)<K := by exact_mod_cast hK
  let X : ℕ → ℝ := fun t => major t/(K:ℝ)
  have hX : Tendsto X atTop atTop := hmajor.atTop_div_const hKr
  have hCX : (fun t => (C t:ℝ)) =o[atTop] X := by
    simpa only [X,div_eq_mul_inv,mul_comm] using hC.const_mul_right (inv_ne_zero hKr.ne')
  have hrem (g : Fin m) : (fun t => (S t g:ℝ)-(K:ℝ)*v g*X t) =o[atTop] X := by
    apply remainder_of_ratio_limit (fun t => (S t g:ℝ)) X ((K:ℝ)*v g) hX
    have h := (hlim g).const_mul (K:ℝ)
    convert h using 1
    funext t
    simp [X,div_eq_mul_inv,mul_comm,mul_left_comm,mul_assoc]
  obtain ⟨E,hE,_,herr⟩ := common_group_remainder S X v K k (fun g => (happrox g).le) hrem
  refine ⟨k,hk,fun g => Nat.even_iff.mp (heven g),hhalf,X,E,hX,hCX,hE,?_⟩
  intro q name hcount
  filter_upwards [hX.eventually (eventually_ge_atTop 0)] with t ht
  intro g
  have hr : (∑j,if name j=g then (1:ℝ) else 0)=(k g:ℝ) := by exact_mod_cast hcount g
  rw [hr]
  exact herr t ht g

end ExactPath.OrderedPattern
