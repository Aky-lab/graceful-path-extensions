import ExactPath.SmallLeafThreeFour
import ExactPath.SpiderFiveEvenTriple

namespace ExactPath.SmallLeafThreeFour
open SmallLeafDoubleJunction

/-- One fixed literal graph for the degree-four/degree-three junction family.
The three outer arms at the degree-four end are even; the two-arm end permits
an odd first arm. The connector has exactly `k+1` edges. -/
def canonicalGraph (u : Fin 3 → ℕ) (hp : ∀ i,0<u i) (a b : ℕ)
    (ha : 2≤a) (hb : 2≤b) (odd : Bool) (k : ℕ) :=
  connectorGraph (SpiderFive.EvenTripleCanonical.graph u hp)
    (SimpleGraph.pathGraph (order a b odd)) (SpiderFive.EvenTripleCanonical.hub u hp)
    (mark a b ha hb odd) k

/-- Ordinary gracefulness on the common canonical graph, with no labeling provider. -/
theorem canonical_graceful (u : Fin 3 → ℕ) (hp : ∀ i,0<u i) (hs : Monotone u)
    (hmin : 2≤u 0) (a b : ℕ) (ha : 2≤a) (hb : 2≤b) (odd : Bool) (k : ℕ) :
    Nonempty (GracefulLabeling (canonicalGraph u hp a b ha hb odd k)
      (2*(∑ i,u i)+order a b odd+k)) := by
  obtain ⟨F,hF⟩ := SpiderFive.EvenTripleCanonical.graceful_zero u hp hs hmin
  obtain ⟨G,hcutG,hG⟩ := path_alpha_zero a b ha hb odd
  have hpos : 0<G.cut := by rw [hcutG]; cases odd <;> dsimp [cut] <;> omega
  have h := SmallLeafZeroConnector.graceful_connector F G _ _ hF hG hpos k
  have hn : 2*(∑ i,u i)+(order a b odd-1)+k+1=2*(∑ i,u i)+order a b odd+k := by
    have hp : 0<order a b odd := by cases odd <;> dsimp [order] <;> omega
    omega
  rw [hn] at h
  exact h

theorem canonical_tree (u : Fin 3 → ℕ) (hp : ∀ i,0<u i) (a b : ℕ)
    (ha : 2≤a) (hb : 2≤b) (odd : Bool) (k : ℕ) :
    (canonicalGraph u hp a b ha hb odd k).IsTree := by
  apply connectorGraph_isTree
  · exact SpiderFive.EvenTripleCanonical.isTree u hp
  · apply pathGraph_isTree
    cases odd <;> dsimp [order] <;> omega

end ExactPath.SmallLeafThreeFour
