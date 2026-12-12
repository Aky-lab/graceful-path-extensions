import ExactPath.SmallLeafDoubleJunction
import ExactPath.SpiderEvenSymmetric

namespace ExactPath.SmallLeafThreeFour
open SmallLeafDoubleJunction

/-- The three-arm end is literal; the two-arm end is a marked path. -/
def nonsymmetricGraph (a b c d e : ℕ) (ha : 2≤a) (hb : 2≤b) (he : 0<e)
    (odd : Bool) (k : ℕ) :=
  connectorGraph (SpiderEvenTriple.graph c d e he)
    (SimpleGraph.pathGraph (order a b odd)) (SpiderEvenTriple.hub c d e)
    (mark a b ha hb odd) k

def symmetricGraph (a b c : ℕ) (ha : 2≤a) (hb : 2≤b) (hc : 0<c)
    (odd : Bool) (k : ℕ) :=
  connectorGraph (SpiderEvenSymmetric.graph c hc)
    (SimpleGraph.pathGraph (order a b odd)) (SpiderEvenSymmetric.hub c)
    (mark a b ha hb odd) k

/-- No bound on the connector length or ratio of outer arm lengths is needed. -/
theorem nonsymmetric (a b c d e : ℕ) (ha : 2≤a) (hb : 2≤b) (hc : 2≤c)
    (hcd : c≤d) (hde : d≤e) (hce : c<e) (odd : Bool) (k : ℕ) :
    Nonempty (GracefulLabeling
      (nonsymmetricGraph a b c d e ha hb (by omega) odd k)
      (2*(c+d+e)+order a b odd+k)) := by
  obtain ⟨F,hF⟩ := SpiderEvenTriple.graceful_zero_nonsymmetric c d e hc hcd hde hce
  obtain ⟨G,hcutG,hG⟩ := path_alpha_zero a b ha hb odd
  have hpos : 0<G.cut := by rw [hcutG]; cases odd <;> dsimp [cut] <;> omega
  have h := SmallLeafZeroConnector.graceful_connector F G _ _ hF hG hpos k
  have hn : (2*e-1+2*(c+d)+1)+(order a b odd-1)+k+1=
      2*(c+d+e)+order a b odd+k := by
    have hp : 0<order a b odd := by cases odd <;> dsimp [order] <;> omega
    omega
  rw [hn] at h
  exact h

theorem symmetric (a b c : ℕ) (ha : 2≤a) (hb : 2≤b) (hc : 0<c)
    (odd : Bool) (k : ℕ) :
    Nonempty (GracefulLabeling (symmetricGraph a b c ha hb hc odd k)
      (6*c+order a b odd+k)) := by
  obtain ⟨F,hF⟩ := SpiderEvenSymmetric.graceful_zero c hc
  obtain ⟨G,hcutG,hG⟩ := path_alpha_zero a b ha hb odd
  have hpos : 0<G.cut := by rw [hcutG]; cases odd <;> dsimp [cut] <;> omega
  have h := SmallLeafZeroConnector.graceful_connector F G _ _ hF hG hpos k
  have hn : 6*c+(order a b odd-1)+k+1=6*c+order a b odd+k := by
    have hp : 0<order a b odd := by cases odd <;> dsimp [order] <;> omega
    omega
  rw [hn] at h
  exact h

theorem nonsymmetric_tree (a b c d e : ℕ) (ha : 2≤a) (hb : 2≤b) (he : 0<e)
    (odd : Bool) (k : ℕ) : (nonsymmetricGraph a b c d e ha hb he odd k).IsTree := by
  apply connectorGraph_isTree
  · exact SpiderEvenTriple.isTree c d e he
  · apply pathGraph_isTree
    cases odd <;> dsimp [order] <;> omega

theorem symmetric_tree (a b c : ℕ) (ha : 2≤a) (hb : 2≤b) (hc : 0<c)
    (odd : Bool) (k : ℕ) : (symmetricGraph a b c ha hb hc odd k).IsTree := by
  apply connectorGraph_isTree
  · exact SpiderEvenSymmetric.isTree c hc
  · apply pathGraph_isTree
    cases odd <;> dsimp [order] <;> omega

end ExactPath.SmallLeafThreeFour
