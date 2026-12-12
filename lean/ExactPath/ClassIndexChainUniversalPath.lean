import ExactPath.ClassIndexChainEquivalence

namespace ExactPath
open scoped BigOperators

 theorem alpha_path_color_parity {n a b : ℕ}
    (F : AlphaIndexing (SimpleGraph.pathGraph (n+1)) a b)
    (hfirst : (F.vertex 0).isLeft = true) (x : Fin (n+1)) :
    (F.vertex x).isLeft = decide (x.val%2=0) := by
  have main : ∀ k (hk : k<n+1), (F.vertex ⟨k,hk⟩).isLeft = decide (k%2=0) := by
    intro k
    induction k with
    | zero => intro hk; simpa using hfirst
    | succ k ih =>
      intro hk
      have hk' : k<n+1 := by omega
      have prev := ih hk'
      have hc := F.cross (show (SimpleGraph.pathGraph (n+1)).Adj ⟨k,hk'⟩ ⟨k+1,hk⟩ by
        simp [SimpleGraph.pathGraph_adj])
      have hflip : decide ((k+1)%2=0) = !decide (k%2=0) := by
        by_cases h : k%2=0
        · have h' : (k+1)%2≠0 := by omega
          simp [h, h']
        · have h' : (k+1)%2=0 := by omega
          simp [h, h']
      rw [hflip, ← prev]
      cases h₁ : (F.vertex ⟨k,hk'⟩).isLeft <;>
        cases h₂ : (F.vertex ⟨k+1,hk⟩).isLeft <;> simp_all
  exact main x.val x.isLt

/-- The actual bipartition of a path has the forced class sizes whenever its
first endpoint is in the first class. No class-balance premise is supplied. -/
theorem alpha_path_class_sizes {n a b : ℕ}
    (F : AlphaIndexing (SimpleGraph.pathGraph (n+1)) a b)
    (hfirst : (F.vertex 0).isLeft = true) : a=(n+2)/2 ∧ b=(n+1)/2 := by
  classical
  let P : Fin (n+1) ≃ (Fin ((n+2)/2) ⊕ Fin ((n+1)/2)) :=
    (finCongr (by omega)).trans (pathPositionEquiv _ _ (by omega))
  have hP (x : Fin (n+1)) : (P x).isLeft = decide (x.val%2=0) := by
    simp only [P, Equiv.trans_apply, finCongr_apply, pathPositionEquiv, Equiv.coe_fn_mk, Fin.val_cast]
    split_ifs with h <;> simp [h]
  let E := F.vertex.symm.trans P
  have hc (x : Fin a ⊕ Fin b) : (E x).isLeft = x.isLeft := by
    change (P (F.vertex.symm x)).isLeft = x.isLeft
    rw [hP, ← alpha_path_color_parity F hfirst]
    simp
  have he := E.sum_comp (fun x => if x.isLeft then (1:ℕ) else 0)
  simp_rw [hc] at he
  have ha : a=(n+2)/2 := by
    simp only [Fintype.sum_sum_type] at he
    simpa using he
  have hcard : n+1=a+b := by simpa using Fintype.card_congr F.vertex
  exact ⟨ha, by omega⟩

/-- Every arbitrary alpha path indexing is balanced after orienting its
endpoint class first. -/
theorem alpha_path_balance_or_swap {n a b : ℕ}
    (F : AlphaIndexing (SimpleGraph.pathGraph (n+1)) a b) :
    (a=(n+2)/2 ∧ b=(n+1)/2 ∧ (F.vertex 0).isLeft=true) ∨
    (b=(n+2)/2 ∧ a=(n+1)/2 ∧ (F.vertex 0).isLeft=false) := by
  cases h : (F.vertex 0).isLeft with
  | false =>
    have hs : (F.swapClasses.vertex 0).isLeft = true := by simp [h]
    obtain ⟨hb, ha⟩ := alpha_path_class_sizes F.swapClasses hs
    exact Or.inr ⟨hb, ha, rfl⟩
  | true =>
    obtain ⟨ha, hb⟩ := alpha_path_class_sizes F h
    exact Or.inl ⟨ha, hb, rfl⟩

/-- Fully universal endpoint-sum identity, with no balance or orientation
assumptions. The common endpoint-class width is the ceiling of half the order. -/
theorem alpha_path_endpoint_sum_universal {n a b : ℕ}
    (F : AlphaIndexing (SimpleGraph.pathGraph (n+1)) a b) :
    classIndex (F.vertex 0) + classIndex (F.vertex (Fin.last n)) = (n+2)/2-1 := by
  rcases alpha_path_balance_or_swap F with ⟨ha,hb,_⟩ | ⟨hb,ha,_⟩
  · have hh : a=b ∨ a=b+1 := by omega
    simpa [ha] using alpha_path_endpoint_sum F hh
  · have hh : b=a ∨ b=a+1 := by omega
    simpa [hb] using alpha_path_endpoint_sum F.swapClasses hh

/-- Opposite-tip transmission for every actual alpha indexing, independently
of the existence constructions and for either orientation. -/
theorem alpha_path_transmission_universal {n a b : ℕ}
    (F : AlphaIndexing (SimpleGraph.pathGraph (n+1)) a b) :
    classDeficit (F.vertex (Fin.last n)) = classIndex (F.vertex 0) := by
  have hs := alpha_path_endpoint_sum_universal F
  rcases alpha_path_balance_or_swap F with ⟨ha,hb,hfirst⟩ | ⟨hb,ha,hfirst⟩
  · have hp := alpha_path_color_parity F hfirst (Fin.last n)
    cases h : F.vertex (Fin.last n) with
    | inl i => simp [h, classDeficit, classIndex] at hs ⊢; omega
    | inr i =>
      simp [h] at hp
      simp [h, classDeficit, classIndex] at hs ⊢
      have hmod : n%2≠0 := by simpa using hp
      omega
  · have hf : (F.swapClasses.vertex 0).isLeft=true := by simp [hfirst]
    have hp := alpha_path_color_parity F.swapClasses hf (Fin.last n)
    cases h : F.vertex (Fin.last n) with
    | inl i =>
      simp [h] at hp
      simp [h, classDeficit, classIndex] at hs ⊢
      have hmod : n%2≠0 := by simpa using hp
      omega
    | inr i => simp [h, classDeficit, classIndex] at hs ⊢; omega

end ExactPath
