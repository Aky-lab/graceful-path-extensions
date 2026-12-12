import ExactPath.SpiderCanonicalLongAdj
import ExactPath.SpiderEvenTripleLarge
import ExactPath.SpiderEvenSymmetric
import ExactPath.SpiderAmalgamationTree
import ExactPath.SpiderAlphaSmall

/-! Canonical five-leg spiders with one odd and four even legs. -/
namespace ExactPath.SpiderFive
open scoped BigOperators

abbrev canonicalGraph (u : Fin 5 → ℕ) (hp : ∀ i,0<u i) :=
  SpiderCanonical.graph (fun i => 2*u i)
    (fun i => by change 0<2*u i; have := hp i; omega)
abbrev canonicalHub (u : Fin 5 → ℕ) (hp : ∀ i,0<u i) :=
  SpiderCanonical.hub (fun i => 2*u i)
    (fun i => by change 0<2*u i; have := hp i; omega)
def pathHub (u : Fin 5 → ℕ) (hp : ∀ i,0<u i) : Fin (2*(u 0+u 1)) :=
  ⟨2*u 0-1,by have := hp 0; omega⟩
noncomputable def nonsymmetricGraph (u : Fin 5 → ℕ) (hp : ∀ i,0<u i) :=
  SpiderAmalgamation.graph (SimpleGraph.pathGraph (2*(u 0+u 1)))
    (SpiderEvenTriple.graph (u 2) (u 3) (u 4) (hp 4))
    (pathHub u hp) (SpiderEvenTriple.hub (u 2) (u 3) (u 4))
noncomputable def symmetricGraph (u : Fin 5 → ℕ) (hp : ∀ i,0<u i) :=
  SpiderAmalgamation.graph (SimpleGraph.pathGraph (2*(u 0+u 1)))
    (SpiderEvenSymmetric.graph (u 2) (hp 2))
    (pathHub u hp) (SpiderEvenSymmetric.hub (u 2))
end ExactPath.SpiderFive
