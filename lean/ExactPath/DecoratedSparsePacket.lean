import ExactPath.DecoratedSparseRootedPorts
import ExactPath.QuotientPacketPortMap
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






noncomputable abbrev liftedVertex (p : Piece k) :=
  (pieceSeed E central k V G m a conn parentPort childPort bit p).Vertex ⊕ Fin (2*t p)

noncomputable abbrev liftedComponent (p : Piece k) :=
  pendantGraph (pieceSeed E central k V G m a conn parentPort childPort bit p).graph
    (pieceSeed E central k V G m a conn parentPort childPort bit p).mark (2*t p)

noncomputable def liftedPorts (hp : ∀p,0<2*t p) :=
  QuotientPacket.rootedPorts (pieceEncoding E length central hc k (fun e => by have := hk e; omega))
    (liftedVertex E central k V G m a conn parentPort childPort bit t)
    (fun p _ => pendantTip (2*t p) (hp p))
    (fun p hi => QuotientPacket.compoundVertex
      (pieceSeed E central k V G m a conn parentPort childPort bit
        ((pieceEncoding E length central hc k (fun e => by have := hk e; omega)).parent p)).mark
      (t ((pieceEncoding E length central hc k (fun e => by have := hk e; omega)).parent p))
      (hp ((pieceEncoding E length central hc k (fun e => by have := hk e; omega)).parent p))
      (fixedExit E length central hc k hk V G m a conn parentPort childPort bit p hi))

noncomputable def liftedGraph (hp : ∀p,0<2*t p) :=
  QuotientPacket.graph ((layout E length central hc).quotient k)
    (liftedVertex E central k V G m a conn parentPort childPort bit t)
    (liftedComponent E central k V G m a conn parentPort childPort bit t)
    (liftedPorts E length central hc k hk V G m a conn parentPort childPort bit t hp)

noncomputable def liftedReassembleIso (hp : ∀p,0<2*t p) :
    liftedGraph E length central hc k hk V G m a conn parentPort childPort bit t hp ≃g
      graph E V G parentPort childPort length := by
  let f := fun p => localCompoundIso E length positive central hc k hk V G m a conn parentPort childPort bit t w hw hwidth hsum p
  let P := packetBridgePorts E length positive central hc k w hw hsum V parentPort childPort
  have heq : QuotientPacket.graph ((layout E length central hc).quotient k)
      (liftedVertex E central k V G m a conn parentPort childPort bit t)
      (liftedComponent E central k V G m a conn parentPort childPort bit t)
      (P.map (fun p => f p))=liftedGraph E length central hc k hk V G m a conn parentPort childPort bit t hp := by
    apply QuotientPacket.ports_graph_eq
    intro e
    have hh := QuotientPacket.map_rooted_ports_endpoints
      (pieceEncoding E length central hc k (fun e => by have := hk e; omega)) P (fun p => f p)
      (computedEntry E length positive central hc k (fun e => by have := hk e; omega) w hw hsum V parentPort childPort)
      (computedExit E length positive central hc k (fun e => by have := hk e; omega) w hw hsum V parentPort childPort)
      (fun v => computed_port_pair E length positive central hc k (fun e => by have := hk e; omega) w hw hsum V parentPort childPort v.val v.property) e
    simp only [f] at hh
    simp_rw [mapped_computedEntry E length positive central hc k hk V G m a conn parentPort childPort bit t w hw hwidth hsum hp,
      mapped_computedExit E length positive central hc k hk V G m a conn parentPort childPort bit t w hw hwidth hsum hp] at hh
    exact hh
  rw [← heq]
  exact (componentIso ((layout E length central hc).quotient k) _ _ _ _ P (fun p => f p)).symm.trans
    (packetReassembleIso E length positive central hc k w hw hsum V G parentPort childPort)

end ExactPath.DecoratedSparse
