import ExactPath.SixArmLongComponent
import ExactPath.SpiderEvenTripleLarge
import ExactPath.SpiderEvenSymmetric
import ExactPath.SpiderAmalgamationTree

/-! # Both actual graph models for the long-largest-leg six-arm construction

The alpha component has arms `2*u0-1, 2*u1, 2*u5`; the ordinary component
has arms `2*u2, 2*u3, 2*u4`. The shared hub is identified literally.
These are actual amalgamated graphs, pending transport to a common canonical
spider representation. No centered-spider existence theorem is assumed.
-/
namespace ExactPath.SixArmLongCone
open scoped BigOperators

noncomputable def nonsymmetricGraph (u : Fin 6 → ℕ)
    (hp : ∀ i, 0<u i) :=
  SpiderAmalgamation.graph
    (SixArm.longComponent (u 0) (u 1) (u 5) (hp 0) (hp 1) (hp 5))
    (SpiderEvenTriple.graph (u 2) (u 3) (u 4) (hp 4))
    (SixArm.longHub (u 0) (u 1) (u 5) (hp 0) (hp 1))
    (SpiderEvenTriple.hub (u 2) (u 3) (u 4))

noncomputable def symmetricGraph (u : Fin 6 → ℕ)
    (hp : ∀ i, 0<u i) :=
  SpiderAmalgamation.graph
    (SixArm.longComponent (u 0) (u 1) (u 5) (hp 0) (hp 1) (hp 5))
    (SpiderEvenSymmetric.graph (u 2) (hp 2))
    (SixArm.longHub (u 0) (u 1) (u 5) (hp 0) (hp 1))
    (SpiderEvenSymmetric.hub (u 2))

 theorem nonsymmetric (u : Fin 6 → ℕ) (hs : Monotone u) (hp : ∀ i, 0<u i)
    (hmin : 2≤u 0) (hlong : u 0+u 1≤u 5) (hne : u 2<u 4) :
    (nonsymmetricGraph u hp).IsTree ∧
      Nonempty (GracefulLabeling (nonsymmetricGraph u hp) (2*(∑ i,u i)-1)) := by
  obtain ⟨g,hcut,hzero⟩ := SixArm.longComponent_alpha_zero (u 0) (u 1) (u 5)
    (hp 0) (hp 1) hlong
  obtain ⟨f,hf⟩ := SpiderEvenTriple.graceful_zero_nonsymmetric (u 2) (u 3) (u 4)
    (by have := hs (show (0:Fin 6)≤2 by decide); omega)
    (hs (by decide)) (hs (by decide)) hne
  have hc : 0<g.cut := by have := hp 0; omega
  have gt := SixArm.longComponent_isTree (u 0) (u 1) (u 5) (hp 0) (hp 1) (hp 5)
  have ft := SpiderEvenTriple.isTree (u 2) (u 3) (u 4) (hp 4)
  refine ⟨SpiderAmalgamation.zeroLabeling_isTree g f _ _ hzero hf hc gt ft,?_⟩
  have F := SpiderAmalgamation.zeroLabeling g f _ _ hzero hf hc
  have hn : (2*u 5-1+(2*(u 0+u 1)-1)+1)+(2*u 4-1+2*(u 2+u 3)+1)=
      2*(∑ i,u i)-1 := by
    simp [Fin.sum_univ_succ]
    have := hp 0; have := hp 4; have := hp 5; omega
  rw [hn] at F
  exact ⟨F⟩

 theorem symmetric (u : Fin 6 → ℕ) (hs : Monotone u) (hp : ∀ i, 0<u i)
    (hlong : u 0+u 1≤u 5) (heq : u 2=u 4) :
    (symmetricGraph u hp).IsTree ∧
      Nonempty (GracefulLabeling (symmetricGraph u hp) (2*(∑ i,u i)-1)) := by
  obtain ⟨g,hcut,hzero⟩ := SixArm.longComponent_alpha_zero (u 0) (u 1) (u 5)
    (hp 0) (hp 1) hlong
  obtain ⟨f,hf⟩ := SpiderEvenSymmetric.graceful_zero (u 2) (hp 2)
  have hc : 0<g.cut := by have := hp 0; omega
  have gt := SixArm.longComponent_isTree (u 0) (u 1) (u 5) (hp 0) (hp 1) (hp 5)
  have ft := SpiderEvenSymmetric.isTree (u 2) (hp 2)
  refine ⟨SpiderAmalgamation.zeroLabeling_isTree g f _ _ hzero hf hc gt ft,?_⟩
  have F := SpiderAmalgamation.zeroLabeling g f _ _ hzero hf hc
  have hn : (2*u 5-1+(2*(u 0+u 1)-1)+1)+6*u 2=2*(∑ i,u i)-1 := by
    have h23 := hs (show (2:Fin 6)≤3 by decide)
    have h34 := hs (show (3:Fin 6)≤4 by decide)
    simp [Fin.sum_univ_succ]
    have := hp 0; have := hp 5; omega
  rw [hn] at F
  exact ⟨F⟩

end ExactPath.SixArmLongCone
