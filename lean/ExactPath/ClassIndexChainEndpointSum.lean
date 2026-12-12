import ExactPath.ClassIndexChainAssembly

namespace ExactPath
open scoped BigOperators

/-- Discrete degree-sum identity on a path, including a one-vertex path. -/
theorem path_adjacent_sum (n : ℕ) (f : Fin (n+1) → ℕ) :
    (∑ i : Fin n, (f i.castSucc + f i.succ)) + f 0 + f (Fin.last n) =
      2 * ∑ i : Fin (n+1), f i := by
  rw [Finset.sum_add_distrib]
  have h₁ := Fin.sum_univ_castSucc f
  have h₂ := Fin.sum_univ_succ f
  omega

theorem fin_index_sum_twice (n : ℕ) :
    2 * (∑ i : Fin n, i.val) = n*(n-1) := by
  change 2 * (∑ i : Fin n, (fun j : ℕ => j) i.val) = _
  rw [Fin.sum_univ_eq_sum_range (fun j : ℕ => j)]
  have h := Finset.sum_range_id_mul_two n
  omega

/-- The endpoint-sum identity holds for every alpha indexing, independently
of the constructive endpoint-existence theorem. -/
theorem alpha_path_endpoint_sum {n a b : ℕ}
    (F : AlphaIndexing (SimpleGraph.pathGraph (n+1)) a b)
    (hab : a=b ∨ a=b+1) :
    classIndex (F.vertex 0) + classIndex (F.vertex (Fin.last n)) = a-1 := by
  classical
  have hcard : n+1=a+b := by
    have h := Fintype.card_congr F.vertex
    simpa using h
  let v : Fin (n+1) → ℕ := fun i => classIndex (F.vertex i)
  have hv : (∑ i : Fin (n+1), v i) =
      (∑ i : Fin a, i.val) + (∑ i : Fin b, i.val) := by
    have h := F.vertex.sum_comp classIndex
    simpa [v, Fintype.sum_sum_type, classIndex] using h
  let E : Fin n ≃ Fin (a+b-1) :=
    (finCongr (by omega)).trans ((pathEdgeEquiv (n+1)).symm.trans F.colors)
  have hedge (i : Fin n) : v i.castSucc + v i.succ = (E i).val := by
    have h := F.edge_sum (pathEdgeAt (n := n+1) ⟨i.val, by have := i.isLt; omega⟩)
    simpa [v, E, pathEdgeAt, pathEdgeEquiv] using h
  have he : (∑ i : Fin n, (v i.castSucc + v i.succ)) =
      ∑ i : Fin (a+b-1), i.val := by
    simp_rw [hedge]
    exact E.sum_comp Fin.val
  have hs := path_adjacent_sum n v
  rw [hv, he] at hs
  have ha := fin_index_sum_twice a
  have hb := fin_index_sum_twice b
  have he' := fin_index_sum_twice (a+b-1)
  have hpos : 0<a := by rcases hab with h|h <;> omega
  rcases hab with h | h
  · subst b
    have hsub : a+a-1 = 2*a-1 := by omega
    have hsub' : a+a-1-1 = 2*(a-1) := by omega
    rw [hsub'] at he'
    have haa : a-1+1=a := by omega
    have hfull : a+a-1=2*(a-1)+1 := by omega
    dsimp [v] at hs
    nlinarith
  · subst a
    have hsub : b+1+b-1 = 2*b := by omega
    rw [hsub] at he' hs
    by_cases hb0 : b=0
    · subst b
      simp_all [v]
    · have hbpos : 0<b := by omega
      have hbsub : b-1+1=b := by omega
      have hesub : 2*b-1+1=2*b := by omega
      dsimp [v] at hs
      simp only [Nat.add_sub_cancel] at ha ⊢
      nlinarith

end ExactPath
