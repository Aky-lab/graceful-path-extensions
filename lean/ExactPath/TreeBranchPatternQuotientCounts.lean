import ExactPath.MultiscaleCountOrder

/-! # Fixed even count selection on literal source-group names -/
noncomputable section
namespace ExactPath.TreeBranchPattern
open MultiscaleAllocation

/-- This transports the simultaneous approximation itself to actual source
indices, retaining the scale and complete weak order rather than choosing new
counts after a graph has been labeled. -/
theorem exists_fixed_even_quotient_counts {I : Type} [Fintype I]
    (v : I → ℝ) (hv : ∀ i,0<v i) (B : ℕ) :
    ∃ K : ℕ,B<K ∧ ∃ k : I → ℕ,
      (∀ i,6≤k i) ∧ (∀ i,k i%2=0) ∧
      (∀ i,|(k i:ℝ)-(K:ℝ)*v i|<epsilon (Fintype.card I)) ∧
      (∀ i j,v i≤v j → k i≤k j) := by
  classical
  let e := Fintype.equivFin I
  obtain ⟨K,hK,k,hk,heven,happrox,_⟩ := exists_fixed_even_piece_counts_six
    (v ∘ e.symm) (fun i=>hv (e.symm i)) B
  let q := k ∘ e
  have hq : ∀ i,|(q i:ℝ)-(K:ℝ)*v i|<epsilon (Fintype.card I) := by
    intro i
    simpa only [q,Function.comp_apply,e.symm_apply_apply] using happrox (e i)
  refine ⟨K,hK,q,fun i=>hk (e i),?_,hq,?_⟩
  · intro i
    obtain ⟨a,ha⟩ := heven (e i)
    change k (e i)%2=0
    omega
  · intro i j hij
    exact count_order_of_approximation v q K (epsilon (Fintype.card I))
      (by have := twice_epsilon_le_sixth (Fintype.card I); linarith) hq hij

/-- Choosing the central source edge by a least limiting ratio guarantees its
packet count is shortest for the same approximation witnesses. -/
theorem exists_fixed_even_quotient_counts_min {I : Type} [Fintype I]
    (v : I → ℝ) (hv : ∀ i,0<v i) (c : I) (hc : ∀ i,v c≤v i) (B : ℕ) :
    ∃ K : ℕ,B<K ∧ ∃ k : I → ℕ,
      (∀ i,6≤k i) ∧ (∀ i,k i%2=0) ∧
      (∀ i,|(k i:ℝ)-(K:ℝ)*v i|<epsilon (Fintype.card I)) ∧
      (∀ i,k c≤k i) ∧ (∀ i j,v i=v j → k i=k j) := by
  obtain ⟨K,hK,k,hk,heven,happrox,horder⟩ := exists_fixed_even_quotient_counts v hv B
  exact ⟨K,hK,k,hk,heven,happrox,fun i=>horder c i (hc i),
    fun i j hij=>Nat.le_antisymm (horder i j hij.le) (horder j i hij.ge)⟩

end ExactPath.TreeBranchPattern
