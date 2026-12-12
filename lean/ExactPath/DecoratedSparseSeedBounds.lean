import ExactPath.DecoratedSparseSeeds

namespace ExactPath.DecoratedSparse
open PacketContraction DecoratedContraction
attribute [local instance] Classical.propDecidable

variable {I : Type} [DecidableEq I] {Q : SimpleGraph I} {root : I}
    (E : RootedEdgeEncoding Q root) (central : {i : I // i≠root}) (hc : E.parent central.val=root)
    (k : {i : I // i≠root} → ℕ) (hk : ∀e,3≤k e)
    (V : I → Type) (G : ∀i,SimpleGraph (V i)) (m : I → ℕ)
    (a : ∀i,AlphaLabeling (G i) (m i)) (conn : ∀i,(G i).Connected)
    (parentPort : ∀e : {i : I // i≠root},V (E.parent e.val))
    (childPort : ∀e : {i : I // i≠root},V e.val) (bit : Piece k → Bool)

 theorem SeedData.card (s : SeedData) : Nat.card s.Vertex=s.edges+1 := by
  rw [Nat.card_congr s.alpha.label,Nat.card_fin]

 theorem SeedData.compound_card (s : SeedData) (t : ℕ) :
    Nat.card (s.Vertex ⊕ Fin (2*t))=s.edges+2*t+1 := by
  letI : Finite s.Vertex := Finite.of_equiv _ s.alpha.label.symm
  rw [Nat.card_sum,s.card,Nat.card_fin]
  omega

 theorem pieceSeed_bound (C : ℕ) (hC : 2≤C) (hm : ∀i,m i+1≤C) (p : Piece k) :
    (pieceSeed E central k V G m a conn parentPort childPort bit p).edges+1≤C := by
  unfold pieceSeed
  split
  · exact hm _
  · split
    · exact hm _
    · change smallOrder (bit p)-1+1≤C
      have := smallOrder_le (bit p)
      have := smallOrder_pos (bit p)
      omega

end ExactPath.DecoratedSparse
