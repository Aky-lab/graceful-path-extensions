import ExactPath.DecoratedSparseRootedEndpoints
import ExactPath.DecoratedSparseSeedOld
import ExactPath.DecoratedSparseSourcePorts
import ExactPath.DecoratedSparseCastPorts
import ExactPath.DecoratedSparseComputedPorts
import ExactPath.GeneralPacketCompoundState
import ExactPath.DecoratedSparseCoordinates

namespace ExactPath.DecoratedSparse
open PacketContraction DecoratedContraction
attribute [local instance] Classical.propDecidable
variable {I : Type} [Fintype I] [DecidableEq I] {Q : SimpleGraph I} {root : I}
    (E : RootedEdgeEncoding Q root) (length : {i : I // i≠root} → ℕ)
    (positive : ∀e,0<length e) (central : {i : I // i≠root}) (hc : E.parent central.val=root)
    (k : {i : I // i≠root} → ℕ) (hk : ∀e,3≤k e)
    (V : I → Type) (G : ∀i,SimpleGraph (V i)) (m : I → ℕ)
    (a : ∀i,AlphaLabeling (G i) (m i)) (conn : ∀i,(G i).Connected)
    (parentPort : ∀e : {i : I // i≠root},V (E.parent e.val))
    (childPort : ∀e : {i : I // i≠root},V e.val) (bit : Piece k → Bool)
    (t : Piece k → ℕ)
    (w : ∀e,Fin (k e) → ℕ) (hw : ∀e i,0<w e i)
    (hwidth : ∀e i,w e i=physicalWidth E central k V G m a conn parentPort childPort bit t e i)
    (hsum : ∀e,∑i,w e i=centralLengths (packetData E length) central e)





 theorem mapped_computedExit_first (hp : ∀p,0<2*t p)
    (e : {i : I // i≠root}) (he : e≠central)
    (hq : (⟨e,⟨0,by have := hk e; omega⟩⟩ : Piece k)≠⟨central,⟨0,by have := hk central; omega⟩⟩) :
    localCompoundIso E length positive central hc k hk V G m a conn parentPort childPort bit t w hw hwidth hsum
      ((pieceEncoding E length central hc k (fun e => by have := hk e; omega)).parent ⟨e,⟨0,by have := hk e; omega⟩⟩)
      (computedExit E length positive central hc k (fun e => by have := hk e; omega) w hw hsum V parentPort childPort ⟨e,⟨0,by have := hk e; omega⟩⟩ hq)=
      QuotientPacket.compoundVertex
        (pieceSeed E central k V G m a conn parentPort childPort bit
          ((pieceEncoding E length central hc k (fun e => by have := hk e; omega)).parent ⟨e,⟨0,by have := hk e; omega⟩⟩)).mark
        (t ((pieceEncoding E length central hc k (fun e => by have := hk e; omega)).parent ⟨e,⟨0,by have := hk e; omega⟩⟩))
        (hp ((pieceEncoding E length central hc k (fun e => by have := hk e; omega)).parent ⟨e,⟨0,by have := hk e; omega⟩⟩))
        (fixedExit E length central hc k hk V G m a conn parentPort childPort bit ⟨e,⟨0,by have := hk e; omega⟩⟩ hq) := by
  simp only [fixedExit,dif_pos rfl]
  simp only [dite_true]
  have hh := compoundVertex_cast_old (pieceSeed E central k V G m a conn parentPort childPort bit) t hp
    (piece_parent_first E length central hc k hk e he)
    (seedVertex E central hc k hk V G m a conn parentPort childPort bit (E.parent e.val) (parentPort e))
  refine (localCompoundIso_seedOldAt E length positive central hc k hk V G m a conn parentPort childPort bit t w hw hwidth hsum
    _ (E.parent e.val) (piece_parent_first E length central hc k hk e he) _ (parentPort e)
    (computedExit_first_source E length positive central hc k (fun e => by have := hk e; omega) w hw hsum V G parentPort childPort e he hq)).trans hh.symm

 theorem mapped_computedExit (hp : ∀p,0<2*t p) (q : Piece k)
    (hq : q≠⟨central,⟨0,by have := hk central; omega⟩⟩) :
    localCompoundIso E length positive central hc k hk V G m a conn parentPort childPort bit t w hw hwidth hsum
      ((pieceEncoding E length central hc k (fun e => by have := hk e; omega)).parent q)
      (computedExit E length positive central hc k (fun e => by have := hk e; omega) w hw hsum V parentPort childPort q hq)=
      QuotientPacket.compoundVertex
        (pieceSeed E central k V G m a conn parentPort childPort bit
          ((pieceEncoding E length central hc k (fun e => by have := hk e; omega)).parent q)).mark
        (t ((pieceEncoding E length central hc k (fun e => by have := hk e; omega)).parent q))
        (hp ((pieceEncoding E length central hc k (fun e => by have := hk e; omega)).parent q))
        (fixedExit E length central hc k hk V G m a conn parentPort childPort bit q hq) := by
  by_cases hi : q.2.val=0
  · rcases q with ⟨e,i⟩
    have hi' : i=⟨0,lt_of_lt_of_le (by decide : 0<3) (hk e)⟩ := Fin.ext hi
    subst i
    have he : e≠central := by
      intro he
      subst e
      exact hq rfl
    exact mapped_computedExit_first E length positive central hc k hk V G m a conn parentPort childPort bit t w hw hwidth hsum hp e he hq
  · exact mapped_computedExit_linear E length positive central hc k hk V G m a conn parentPort childPort bit t w hw hwidth hsum hp q hq hi

end ExactPath.DecoratedSparse
