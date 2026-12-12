import ExactPath.RootedEdgeEncoding

namespace ExactPath
open scoped BigOperators

/-- Every nonnegative edge cost admits a rooted cumulative budget bounded by
the literal total cost. Injective topological ranks prevent any double charge. -/
theorem exists_rooted_total_budget {V : Type*} [Fintype V]
    {G : SimpleGraph V} {r : V} (E : RootedEdgeEncoding G r)
    (cost : V → ℕ) (C : ℕ) :
    ∃ L : V → ℕ, L r=C ∧
      (∀ v,v≠r → L (E.parent v)+cost v≤L v) ∧
      (∀ v,L v≤C+∑ x : V,cost x) := by
  classical
  let budgetPrefix (v : V) : Finset V :=
    Finset.univ.filter (fun x => x≠r ∧ E.rank x≤E.rank v)
  let L (v : V) : ℕ := C+∑ x∈budgetPrefix v,cost x
  have hroot : budgetPrefix r=∅ := by
    ext x
    simp only [budgetPrefix,Finset.mem_filter,Finset.mem_univ,true_and,
      Finset.notMem_empty,iff_false]
    intro hx
    have he : E.rank x=E.rank r := by rw [E.root_rank] at *; omega
    exact hx.1 (E.rank_injective he)
  refine ⟨L,?_,?_,?_⟩
  · simp [L,hroot]
  · intro v hv
    let x : V := v
    have hpar := E.parent_lt v hv
    have hxnot : x∉budgetPrefix (E.parent v) := by
      simp only [budgetPrefix,Finset.mem_filter,Finset.mem_univ,true_and]
      intro hh
      exact (not_le_of_gt hpar) hh.2
    have hsub : insert x (budgetPrefix (E.parent v))⊆budgetPrefix v := by
      intro y hy
      rcases Finset.mem_insert.mp hy with rfl|hy
      · simp [budgetPrefix,x,hv]
      · simp only [budgetPrefix,Finset.mem_filter,Finset.mem_univ,true_and] at hy ⊢
        exact ⟨hy.1,hy.2.trans hpar.le⟩
    have hh := Finset.sum_le_sum_of_subset_of_nonneg hsub
      (fun y _ _ => Nat.zero_le (cost y))
    rw [Finset.sum_insert hxnot] at hh
    dsimp [L,x]
    linarith
  · intro v
    have hh : (∑ x∈budgetPrefix v,cost x)≤∑ x : V,cost x :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
        (fun y _ _ => Nat.zero_le (cost y))
    exact Nat.add_le_add_left hh C

end ExactPath
