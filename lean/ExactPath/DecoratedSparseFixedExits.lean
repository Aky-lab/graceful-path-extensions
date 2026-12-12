import ExactPath.DecoratedSparseSeeds

namespace ExactPath.DecoratedSparse
open PacketContraction DecoratedContraction
variable {I : Type} [Fintype I] [DecidableEq I] {Q : SimpleGraph I} {root : I}
    (E : RootedEdgeEncoding Q root) (length : {i : I // i≠root} → ℕ)
    (central : {i : I // i≠root}) (hc : E.parent central.val=root)
    (k : {i : I // i≠root} → ℕ) (hk : ∀e,3≤k e)
    (V : I → Type) (G : ∀i,SimpleGraph (V i)) (m : I → ℕ)
    (a : ∀i,AlphaLabeling (G i) (m i)) (conn : ∀i,(G i).Connected)
    (parentPort : ∀e : {i : I // i≠root},V (E.parent e.val))
    (childPort : ∀e : {i : I // i≠root},V e.val) (bit : Piece k → Bool)

/-- All exits are selected before tail lengths: original incidence vertices
for group attachments, the fixed old endpoint for ordinary continuation, and
the root compound's far tip for the first central continuation. -/
noncomputable def fixedExit (q : Piece k)
    (hq : q≠⟨central,⟨0,by have := hk central; omega⟩⟩) :
    Unit ⊕ (pieceSeed E central k V G m a conn parentPort childPort bit
      ((pieceEncoding E length central hc k (fun e => by have := hk e; omega)).parent q)).Vertex := by
  let F := fun p : Piece k => Unit ⊕ (pieceSeed E central k V G m a conn parentPort childPort bit p).Vertex
  rcases q with ⟨e,i⟩
  by_cases hz : i.val=0
  · have hi : i=⟨0,by have := hk e; omega⟩ := Fin.ext hz
    have he : e≠central := by
      intro he
      subst e
      exact hq (congrArg (fun j : Fin (k central) => (⟨central,j⟩ : Piece k)) hi)
    have hp : (pieceEncoding E length central hc k (fun e => by have := hk e; omega)).parent ⟨e,i⟩=
        seedPiece central k hk (E.parent e.val) :=
      (congrArg (fun j : Fin (k e) => (pieceEncoding E length central hc k (fun e => by have := hk e; omega)).parent ⟨e,j⟩) hi).trans
        (piece_parent_first E length central hc k hk e he)
    exact Eq.mp (congrArg F hp.symm) (Sum.inr
      (seedVertex E central hc k hk V G m a conn parentPort childPort bit (E.parent e.val) (parentPort e)))
  · let p := (pieceEncoding E length central hc k (fun e => by have := hk e; omega)).parent ⟨e,i⟩
    have hp := piece_parent_linear E length central hc k hk e i hz
    by_cases hf : p.1=central ∧ p.2.val=0
    · exact Sum.inl ()
    · have hl : p.2.val+1≠k p.1 := by
        dsimp only [p]
        rw [hp]
        change i.val-1+1≠k e
        have := i.isLt
        omega
      exact Sum.inr (ordinarySeedLast E central k V G m a conn parentPort childPort bit p hl hf)

end ExactPath.DecoratedSparse
