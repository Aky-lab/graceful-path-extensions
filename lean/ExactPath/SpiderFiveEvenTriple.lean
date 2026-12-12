import ExactPath.SpiderFiveEvenTripleSymmetric

/-! Centered graceful labelings on the canonical singleton-and-three-path graph. -/
namespace ExactPath.SpiderFive.EvenTripleCanonical
open scoped BigOperators

theorem isTree (u : Fin 3 → ℕ) (hp : ∀ i,0<u i) : (graph u hp).IsTree :=
  SpiderAlphaSmall.canonical_isTree _ _

/-- The equal-arm case works for every positive half-width. -/
theorem graceful_zero_equal (t : ℕ) (ht : 0<t) :
    ∃ f : GracefulLabeling (graph (fun _ => t) (fun _ => ht)) (6*t),
      (f.label (hub (fun _ => t) (fun _ => ht))).val=0 := by
  obtain ⟨f,hf⟩ := SpiderEvenSymmetric.graceful_zero t ht
  exact ⟨f.pullback (symmetricIso t ht),hf⟩

/-- The only assumptions are the source parity, sorted widths, and minimum
half-width two. The two actual centered constructions are transported explicitly. -/
theorem graceful_zero (u : Fin 3 → ℕ) (hp : ∀ i,0<u i) (hs : Monotone u)
    (hmin : 2≤u 0) :
    ∃ f : GracefulLabeling (graph u hp) (2*(∑ i,u i)),
      (f.label (hub u hp)).val=0 := by
  have h01 := hs (show (0:Fin 3)≤1 by decide)
  have h12 := hs (show (1:Fin 3)≤2 by decide)
  by_cases he : u 0=u 2
  · have hu : ∃ t,u=fun _ => t := by
      refine ⟨u 0,?_⟩
      funext i
      fin_cases i <;> dsimp <;> omega
    obtain ⟨t,rfl⟩ := hu
    have hn : 6*t=2*(∑ i : Fin 3,t) := by simp; omega
    rw [←hn]
    exact graceful_zero_equal t (hp 0)
  · obtain ⟨f,hf⟩ := SpiderEvenTriple.graceful_zero_nonsymmetric
      (u 0) (u 1) (u 2) hmin h01 h12 (by omega)
    have hn : 2*u 2-1+2*(u 0+u 1)+1=2*(∑ i,u i) := by
      simp [Fin.sum_univ_succ]
      have := hp 2; omega
    have H : ∃ F : GracefulLabeling (graph u hp)
        (2*u 2-1+2*(u 0+u 1)+1), (F.label (hub u hp)).val=0 :=
      ⟨f.pullback (nonsymmetricIso u hp),hf⟩
    rwa [hn] at H

end ExactPath.SpiderFive.EvenTripleCanonical
