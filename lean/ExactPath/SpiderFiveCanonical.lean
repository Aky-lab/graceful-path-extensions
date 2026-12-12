import ExactPath.SpiderFiveTransportSymmetric

/-! Ordinary graceful labelings for the literal canonical five-leg parity family.
The last three even legs are sorted; the first two widths need not be ordered. -/
namespace ExactPath.SpiderFive
open scoped BigOperators

/-- No centered-spider oracle occurs: both constituent labelings are constructed. -/
theorem nonsymmetric_graceful (u : Fin 5 → ℕ) (hp : ∀ i,0<u i)
    (h2 : 2≤u 2) (h23 : u 2≤u 3) (h34 : u 3≤u 4) (h24 : u 2<u 4) :
    Nonempty (GracefulLabeling (canonicalGraph u hp) (2*(∑ i,u i)-1)) := by
  obtain ⟨g,hcut,hzero⟩ := PathZero.even (u 0+u 1) (pathHub u hp)
  obtain ⟨f,hf⟩ := SpiderEvenTriple.graceful_zero_nonsymmetric
    (u 2) (u 3) (u 4) h2 h23 h34 h24
  have hc : 0<g.cut := by have := hp 0; omega
  have F := SpiderAmalgamation.zeroLabeling g f _ _ hzero hf hc
  have hn : (2*(u 0+u 1)-1)+(2*u 4-1+2*(u 2+u 3)+1)=2*(∑ i,u i)-1 := by
    simp [Fin.sum_univ_succ]
    have := hp 0; have := hp 4; omega
  rw [hn] at F
  exact ⟨F.pullback (nonsymmetricIso u hp)⟩

theorem symmetric_graceful (u : Fin 5 → ℕ) (hp : ∀ i,0<u i)
    (h23 : u 2=u 3) (h24 : u 2=u 4) :
    Nonempty (GracefulLabeling (canonicalGraph u hp) (2*(∑ i,u i)-1)) := by
  obtain ⟨g,hcut,hzero⟩ := PathZero.even (u 0+u 1) (pathHub u hp)
  obtain ⟨f,hf⟩ := SpiderEvenSymmetric.graceful_zero (u 2) (hp 2)
  have hc : 0<g.cut := by have := hp 0; omega
  have F := SpiderAmalgamation.zeroLabeling g f _ _ hzero hf hc
  have hn : (2*(u 0+u 1)-1)+6*u 2=2*(∑ i,u i)-1 := by
    simp [Fin.sum_univ_succ]
    have := hp 0; omega
  rw [hn] at F
  exact ⟨F.pullback (symmetricIso u hp h23 h24)⟩

/-- The canonical arms have lengths `2*u0-1,2*u1,2*u2,2*u3,2*u4`.
All half-widths at least two suffice; only the last three must be sorted. -/
theorem canonical_graceful (u : Fin 5 → ℕ) (hp : ∀ i,2≤u i)
    (h23 : u 2≤u 3) (h34 : u 3≤u 4) :
    Nonempty (GracefulLabeling
      (SpiderCanonical.graph (fun i => 2*u i)
        (fun i => by change 0<2*u i; have := hp i; omega))
      (2*(∑ i,u i)-1)) := by
  have hp' : ∀ i,0<u i := fun i => by have := hp i; omega
  by_cases h : u 2=u 4
  · exact symmetric_graceful u hp' (by omega) h
  · exact nonsymmetric_graceful u hp' (hp 2) h23 h34 (by omega)

theorem canonical_graceful_tree (u : Fin 5 → ℕ) (hp : ∀ i,2≤u i)
    (h23 : u 2≤u 3) (h34 : u 3≤u 4) :
    (SpiderCanonical.graph (fun i => 2*u i)
      (fun i => by change 0<2*u i; have := hp i; omega)).IsTree ∧
    Nonempty (GracefulLabeling
      (SpiderCanonical.graph (fun i => 2*u i)
        (fun i => by change 0<2*u i; have := hp i; omega))
      (2*(∑ i,u i)-1)) :=
  ⟨SpiderAlphaSmall.canonical_isTree _ _,canonical_graceful u hp h23 h34⟩

end ExactPath.SpiderFive
