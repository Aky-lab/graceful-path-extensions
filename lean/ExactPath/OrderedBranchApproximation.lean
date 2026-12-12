import ExactPath.SimultaneousApproximation

/-! Finite strict earlier-nonancestor inequalities survive the same chosen
simultaneous approximation used in the compound construction. -/
namespace ExactPath
open scoped BigOperators

 theorem exists_large_even_approximation_preserving_earlier_sums
    {I : Type*} [Fintype I] (v : I → ℝ) (hv : ∀ i,0<v i)
    (earlier : I → Finset I) (hgap : ∀ i,∑ j∈earlier i,v j<v i)
    (eps : ℝ) (heps : 0<eps) (B : ℕ) :
    ∃ K : ℕ,B<K ∧ ∃ k : I → ℕ,
      (∀ i,8≤k i) ∧ (∀ i,Even (k i)) ∧
      (∀ i,|(k i:ℝ)-(K:ℝ)*v i|<eps) ∧
      (∀ i j,v i=v j → k i=k j) ∧
      (∀ i,∑ j∈earlier i,k j<k i) ∧
      (∀ i,∑ j∈earlier i,k j/2<k i/2) := by
  classical
  let gap := fun i=>v i-∑ j∈earlier i,v j
  have hpos : ∀ i,0<gap i := fun i=>sub_pos.mpr (hgap i)
  let error := fun i=>((earlier i).card+1:ℝ)*eps
  obtain ⟨K,hK,hmargin,k,hk,heven,ha,heq⟩ :=
    exists_large_simultaneous_even_approximation_with_margins v hv eps heps B 8 gap hpos error
  have horder (i : I) : ∑ j∈earlier i,k j<k i := by
    have hsum : (∑ j∈earlier i,(k j:ℝ)) ≤
        (K:ℝ)*(∑ j∈earlier i,v j)+(earlier i).card*eps := by
      calc
        _ ≤ ∑ j∈earlier i,((K:ℝ)*v j+eps) := by
          apply Finset.sum_le_sum
          intro j hj
          have h := (abs_lt.mp (ha j)).2
          linarith
        _ = _ := by
          rw [Finset.sum_add_distrib,←Finset.mul_sum,Finset.sum_const,nsmul_eq_mul]
    have hi := (abs_lt.mp (ha i)).1
    have hm := hmargin i
    dsimp [gap,error] at hm
    have hn : (∑ j∈earlier i,(k j:ℝ))<(k i:ℝ) := by nlinarith
    exact_mod_cast hn
  refine ⟨K,hK,k,hk,heven,ha,heq,horder,?_⟩
  have hu (i : I) : k i=2*(k i/2) := by
    obtain ⟨a,ha⟩ := heven i
    omega
  intro i
  have hh := horder i
  have hs : (∑ j∈earlier i,k j)=2*(∑ j∈earlier i,k j/2) := by
    calc
      _ = ∑ j∈earlier i,2*(k j/2) := Finset.sum_congr rfl (fun j _=>hu j)
      _ = _ := (Finset.mul_sum _ _ _).symm
  rw [hs,hu i] at hh
  omega

/-- A positive relative margin yields the strict limiting inequality, including
an empty earlier set. No positive lower bound on the earlier sum is assumed. -/
theorem strict_earlier_sum_of_relative_margin {I : Type*} (v : I → ℝ)
    (hv : ∀ i,0<v i) (earlier : I → Finset I) (eta : ℝ) (heta : 0<eta)
    (hrel : ∀ i,(1+eta)*(∑ j∈earlier i,v j)≤v i) :
    ∀ i,∑ j∈earlier i,v j<v i := by
  intro i
  have hs : 0≤∑ j∈earlier i,v j := Finset.sum_nonneg (fun j _=>(hv j).le)
  by_cases hz : (∑ j∈earlier i,v j)=0
  · simpa only [hz] using hv i
  · have hp := mul_pos heta (lt_of_le_of_ne hs (Ne.symm hz))
    have hh := hrel i
    nlinarith

end ExactPath
