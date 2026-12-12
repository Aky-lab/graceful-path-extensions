import ExactPath.SixArmTransportLongSymmetric
import ExactPath.SixArmTransportShort

/-! # Six prescribed arms with the least half-length at least two

All cases now land on one literal graph with leg lengths
`2*u0-1, 2*u1, ..., 2*u5`. The statement assumes only numeric hypotheses,
not constituent labelings, graph-isomorphism providers, or whole-spider oracles.
-/
namespace ExactPath.SixArmTransport
open scoped BigOperators

/-- Unequal ordinary-component arms in the long-largest-arm cone. -/
theorem long_nonsymmetric (u : Fin 6 → ℕ) (hs : Monotone u) (hp : ∀ i,0<u i)
    (hmin : 2≤u 0) (hlong : u 0+u 1≤u 5) (hne : u 2<u 4) :
    (SpiderCanonical.sixGraph u hp).IsTree ∧
      Nonempty (GracefulLabeling (SpiderCanonical.sixGraph u hp) (2*(∑ i,u i)-1)) := by
  obtain ⟨ht,⟨f⟩⟩ := SixArmLongCone.nonsymmetric u hs hp hmin hlong hne
  exact ⟨(nonsymmetricIso u hp).isTree_iff.mpr ht,⟨f.pullback (nonsymmetricIso u hp)⟩⟩

/-- Equal ordinary-component arms in the long-largest-arm cone. -/
theorem long_symmetric (u : Fin 6 → ℕ) (hs : Monotone u) (hp : ∀ i,0<u i)
    (hlong : u 0+u 1≤u 5) (heq : u 2=u 4) :
    (SpiderCanonical.sixGraph u hp).IsTree ∧
      Nonempty (GracefulLabeling (SpiderCanonical.sixGraph u hp) (2*(∑ i,u i)-1)) := by
  have h23 : u 2=u 3 := by
    have := hs (show (2:Fin 6)≤3 by decide)
    have := hs (show (3:Fin 6)≤4 by decide)
    omega
  obtain ⟨ht,⟨f⟩⟩ := SixArmLongCone.symmetric u hs hp hlong heq
  exact ⟨(symmetricIso u hp h23 heq).isTree_iff.mpr ht,
    ⟨f.pullback (symmetricIso u hp h23 heq)⟩⟩

/-- Every long-largest-arm case, with no graph or labeling provider. -/
theorem long (u : Fin 6 → ℕ) (hs : Monotone u) (hp : ∀ i,0<u i)
    (hmin : 2≤u 0) (hlong : u 0+u 1≤u 5) :
    (SpiderCanonical.sixGraph u hp).IsTree ∧
      Nonempty (GracefulLabeling (SpiderCanonical.sixGraph u hp) (2*(∑ i,u i)-1)) := by
  by_cases heq : u 2=u 4
  · exact long_symmetric u hs hp hlong heq
  · exact long_nonsymmetric u hs hp hmin hlong
      (by have := hs (show (2:Fin 6)≤4 by decide); omega)

/-- The complete short/long split for the canonical six-arm family. -/
theorem graceful_labeling (u : Fin 6 → ℕ) (hs : Monotone u) (hp : ∀ i,0<u i)
    (hmin : 2≤u 0) :
    (SpiderCanonical.sixGraph u hp).IsTree ∧
      Nonempty (GracefulLabeling (SpiderCanonical.sixGraph u hp) (2*(∑ i,u i)-1)) := by
  by_cases hshort : u 5<u 0+u 1
  · obtain ⟨f,hf⟩ := short_graceful_zero u hs hp hshort
    exact ⟨short_tree u hs hp hshort,⟨f⟩⟩
  · exact long u hs hp hmin (by omega)

/-- Existential graceful form of the complete six-arm construction. -/
theorem graceful (u : Fin 6 → ℕ) (hs : Monotone u) (hp : ∀ i,0<u i)
    (hmin : 2≤u 0) : Graceful (SpiderCanonical.sixGraph u hp) :=
  ⟨2*(∑ i,u i)-1,(graceful_labeling u hs hp hmin).2⟩

end ExactPath.SixArmTransport
