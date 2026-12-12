import ExactPath.SmallLeafZeroConnector
import ExactPath.SpiderEvenTripleLarge

namespace ExactPath.SmallLeafDoubleJunction

/-- `odd=true` shortens the first even arm by one. -/
def order (a b : ℕ) (odd : Bool) : ℕ := if odd then 2*(a+b) else 2*(a+b)+1

def cut (a b : ℕ) (odd : Bool) : ℕ := if odd then a+b else a+b+1

def mark (a b : ℕ) (ha : 2≤a) (hb : 2≤b) (odd : Bool) : Fin (order a b odd) :=
  ⟨if odd then 2*a-1 else 2*a,by cases odd <;> dsimp [order] <;> omega⟩

theorem path_alpha_zero (a b : ℕ) (ha : 2≤a) (hb : 2≤b) (odd : Bool) :
    ∃ f : AlphaLabeling (SimpleGraph.pathGraph (order a b odd)) (order a b odd-1),
      f.cut=cut a b odd ∧ (f.label (mark a b ha hb odd)).val=0 := by
  cases odd with
  | true => exact PathZero.even (a+b) (mark a b ha hb true)
  | false =>
    have h := PathZero.even_arms a b ha hb
    simpa [order,cut,mark] using h

/-- All four matching-compatible parity choices of the two marked paths. -/
def internal (e f : Bool) (t : ℕ) := 2*t+if e=f then 0 else 1

def graph (a b c d : ℕ) (ha : 2≤a) (hb : 2≤b) (hc : 2≤c) (hd : 2≤d)
    (e f : Bool) (t : ℕ) :=
  connectorGraph (SimpleGraph.pathGraph (order a b e))
    (SimpleGraph.pathGraph (order c d f)) (mark a b ha hb e) (mark c d hc hd f)
    (internal e f t)

 theorem balanced_alpha (a b c d : ℕ) (ha : 2≤a) (hb : 2≤b) (hc : 2≤c) (hd : 2≤d)
    (e f : Bool) (t : ℕ) :
    ∃ A : AlphaLabeling (graph a b c d ha hb hc hd e f t)
      ((order a b e-1)+(order c d f-1)+internal e f t+1),
      2*A.cut=(order a b e-1)+(order c d f-1)+internal e f t+2 := by
  obtain ⟨F,hcF,hF⟩ := path_alpha_zero a b ha hb e
  obtain ⟨G,hcG,hG⟩ := path_alpha_zero c d hc hd f
  have hpF : 0<F.cut := by rw [hcF]; cases e <;> dsimp [cut] <;> omega
  have hpG : 0<G.cut := by rw [hcG]; cases f <;> dsimp [cut] <;> omega
  obtain ⟨A,hA⟩ := SmallLeafZeroConnector.alpha_connector_cut F G _ _ hF hG hpF hpG
    (internal e f t)
  refine ⟨A,?_⟩
  rw [hA,hcF,hcG]
  have hbound : cut a b e≤(order a b e-1)+1 := by
    cases e <;> dsimp [cut,order] <;> omega
  cases e <;> cases f <;> dsimp [internal] <;>
    try simp only [if_true, Bool.false_eq_true, Bool.true_eq_false,if_false,Nat.add_zero]
  all_goals
    first | rw [SmallLeafZeroTail.tailCut_even _ _ t hbound]
          | rw [SmallLeafZeroTail.tailCut_odd _ _ t hbound]
  all_goals dsimp [cut,order]; omega

 theorem isTree (a b c d : ℕ) (ha : 2≤a) (hb : 2≤b) (hc : 2≤c) (hd : 2≤d)
    (e f : Bool) (t : ℕ) : (graph a b c d ha hb hc hd e f t).IsTree := by
  apply connectorGraph_isTree
  · apply pathGraph_isTree
    cases e <;> dsimp [order] <;> omega
  · apply pathGraph_isTree
    cases f <;> dsimp [order] <;> omega

/-- Midpoint-cut version ready for the balanced quotient lift. -/
theorem midpoint_alpha (a b c d : ℕ) (ha : 2≤a) (hb : 2≤b) (hc : 2≤c) (hd : 2≤d)
    (e f : Bool) (t : ℕ) :
    ∃ A : AlphaLabeling (graph a b c d ha hb hc hd e f t)
      ((order a b e-1)+(order c d f-1)+internal e f t+1),
      A.cut=((order a b e-1)+(order c d f-1)+internal e f t+2)/2 := by
  obtain ⟨A,hA⟩ := balanced_alpha a b c d ha hb hc hd e f t
  exact ⟨A,by omega⟩

end ExactPath.SmallLeafDoubleJunction
