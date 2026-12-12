import ExactPath.DecoratedSparseLocalExits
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




 theorem localCompoundIso_rootExit_of (p : Piece k) (hf : p.1=central ∧ p.2.val=0)
    (ht : 0<2*t p)
    (z : Σx : Fin (w p.1 p.2),packetFiber E length positive central hc k w hw hsum V ⟨p,x⟩)
    (hz : z.1.val+1=w p.1 p.2) :
    localCompoundIso E length positive central hc k hk V G m a conn parentPort childPort bit t w hw hwidth hsum p z=
      pendantTip (2*t p) ht := by
  rcases p with ⟨e,i⟩
  obtain ⟨he,hi⟩ := hf
  dsimp only at he hi
  subst e
  exact localCompoundIso_rootExit E length positive central hc k hk V G m a conn parentPort childPort bit t w hw hwidth hsum i hi ht z.1 hz z.2

 theorem mapped_computedEntry (hp : ∀p,0<2*t p) (q : Piece k)
    (hq : q≠⟨central,⟨0,by have := hk central; omega⟩⟩) :
    localCompoundIso E length positive central hc k hk V G m a conn parentPort childPort bit t w hw hwidth hsum q
      (computedEntry E length positive central hc k (fun e => by have := hk e; omega) w hw hsum V parentPort childPort q hq)=
      pendantTip (2*t q) (hp q) := by
  apply localCompoundIso_entry
  · rintro ⟨he,hi⟩
    apply hq
    cases q with | mk e i =>
      dsimp only at he hi
      subst e
      exact congrArg (fun j : Fin (k central) => (⟨central,j⟩ : Piece k)) (Fin.ext hi)
  · rfl

 theorem mapped_computedExit_linear (hp : ∀p,0<2*t p) (q : Piece k)
    (hq : q≠⟨central,⟨0,by have := hk central; omega⟩⟩) (hi : q.2.val≠0) :
    localCompoundIso E length positive central hc k hk V G m a conn parentPort childPort bit t w hw hwidth hsum
      ((pieceEncoding E length central hc k (fun e => by have := hk e; omega)).parent q)
      (computedExit E length positive central hc k (fun e => by have := hk e; omega) w hw hsum V parentPort childPort q hq)=
      QuotientPacket.compoundVertex
        (pieceSeed E central k V G m a conn parentPort childPort bit
          ((pieceEncoding E length central hc k (fun e => by have := hk e; omega)).parent q)).mark
        (t ((pieceEncoding E length central hc k (fun e => by have := hk e; omega)).parent q))
        (hp ((pieceEncoding E length central hc k (fun e => by have := hk e; omega)).parent q))
        (fixedExit E length central hc k hk V G m a conn parentPort childPort bit q hq) := by
  rcases q with ⟨e,i⟩
  have hx := parentSpinePort_linear (layout E length central hc) k (fun e => by have := hk e; omega)
    central (layout_root_unique E length central hc) w hw ⟨e,i⟩ hq hi
  simp only [fixedExit,hi,dite_false]
  split_ifs with hf
  · exact localCompoundIso_rootExit_of E length positive central hc k hk V G m a conn parentPort childPort bit t w hw hwidth hsum _ hf _ _ hx
  · exact localCompoundIso_ordinaryExit E length positive central hc k hk V G m a conn parentPort childPort bit t w hw hwidth hsum _ _ hf _ hx _

end ExactPath.DecoratedSparse
