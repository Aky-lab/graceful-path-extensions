import ExactPath.MultiscaleAllocationLargeCounts

namespace ExactPath.MultiscaleAllocation

/-- Sub-half-unit approximation preserves the complete weak order of the
limiting ratios in the integer piece counts, not only equality classes. -/
theorem count_order_of_approximation {I : Type*} (v : I → ℝ) (k : I → ℕ)
    (K : ℕ) (err : ℝ) (herr : 2*err<1)
    (happrox : ∀ i,|(k i:ℝ)-(K:ℝ)*v i|<err)
    {i j : I} (hij : v i≤v j) : k i≤k j := by
  have hi := (abs_lt.mp (happrox i)).2
  have hj := (abs_lt.mp (happrox j)).1
  have hm := mul_le_mul_of_nonneg_left hij (Nat.cast_nonneg (α:=ℝ) K)
  by_contra h
  have hn : k j+1≤k i := by omega
  have hn' : (k j:ℝ)+1≤k i := by exact_mod_cast hn
  linarith

 theorem epsilon_preserves_count_order {m : ℕ} (v : Fin m → ℝ) (k : Fin m → ℕ)
    (K : ℕ) (happrox : ∀ i,|(k i:ℝ)-(K:ℝ)*v i|<epsilon m)
    {i j : Fin m} (hij : v i≤v j) : k i≤k j := by
  apply count_order_of_approximation v k K (epsilon m) _ happrox hij
  have hh := twice_epsilon_le_sixth m
  linarith

/-- Sorted even counts at least six give exactly the canonical half-counts
needed by the supplied six-arm parity theorem. -/
theorem six_half_counts (k : Fin 6 → ℕ) (hk : ∀ i,6≤k i)
    (heven : ∀ i,Even (k i)) (hmono : Monotone k) :
    ∃ u : Fin 6 → ℕ,(∀ i,k i=2*u i) ∧ (∀ i,3≤u i) ∧ Monotone u := by
  let u := fun i => k i/2
  have hu (i : Fin 6) : k i=2*u i := by
    obtain ⟨a,ha⟩ := heven i
    dsimp [u]
    omega
  refine ⟨u,hu,fun i => by have := hk i; have := hu i; omega,?_⟩
  intro i j hij
  have := hmono hij
  have := hu i
  have := hu j
  omega

end ExactPath.MultiscaleAllocation
