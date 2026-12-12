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


def parityBit (B : Piece k → ℕ) (p : Piece k) : Bool := decide (B p=1)

 theorem smallSeed_parity (B : Piece k → ℕ) (hB : ∀p,B p≤1) (p : Piece k) :
    (smallSeed (parityBit k B p)).edges+1=if B p=1 then 1 else 2 := by
  by_cases h : B p=1 <;> simp [smallSeed,parityBit,smallOrder,h]

include hc hk in
 theorem pieceSeed_parity (B : Piece k → ℕ) (hB : ∀p,B p≤1)
    (hm : ∀i,(m i+1)%2=B (seedPiece central k hk i)%2) (p : Piece k) :
    ((pieceSeed E central k V G m a conn parentPort childPort (parityBit k B) p).edges+1)%2=B p%2 := by
  rcases p with ⟨e,i⟩
  by_cases hl : i.val+1=k e
  · have he : seedPiece central k hk e.val=⟨e,i⟩ := by
      rw [seedPiece_nonroot central k hk e]
      apply congrArg (Sigma.mk e)
      apply Fin.ext
      dsimp only
      omega
    simpa only [pieceSeed,hl,ite_true,originalSeed,he] using hm e.val
  · by_cases hf : e=central ∧ i.val=0
    · obtain ⟨he,hi⟩ := hf
      subst e
      have he : seedPiece central k hk root=⟨central,i⟩ := by
        rw [seedPiece_root]
        apply congrArg (Sigma.mk central)
        exact Fin.ext hi.symm
      have hn : ¬1=k central := by have := hk central; omega
      simpa only [pieceSeed,hl,ite_false,hi,eq_self_iff_true,and_self,ite_true,originalSeed,hc,he,hn,Nat.zero_add] using hm root
    · simp only [pieceSeed,hl,ite_false,hf]
      rw [smallSeed_parity k B hB]
      have hb := hB ⟨e,i⟩
      split_ifs with h <;> omega

end ExactPath.DecoratedSparse
