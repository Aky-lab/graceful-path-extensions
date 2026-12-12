import ExactPath.DecoratedSparseInflatedPorts

namespace ExactPath.DecoratedSparse
open PacketContraction DecoratedContraction
universe v
variable {I : Type} [Fintype I] {Q : SimpleGraph I} {root : I}
    (E : RootedEdgeEncoding Q root) (length : {i : I // i≠root} → ℕ)
    (positive : ∀e,0<length e) (central : {i : I // i≠root}) (hc : E.parent central.val=root)
    (k : {i : I // i≠root} → ℕ) (hk : ∀e,0<k e) (w : ∀e,Fin (k e) → ℕ)
    (hw : ∀e i,0<w e i)
    (hsum : ∀e,∑i,w e i=centralLengths (packetData E length) central e)
    (V : I → Type v)
    (parentPort : ∀e : {i : I // i≠root},V (E.parent e.val))
    (childPort : ∀e : {i : I // i≠root},V e.val)

noncomputable abbrev exitCoordinate (q : Piece k) (hq : q≠⟨central,⟨0,hk central⟩⟩) :=
  parentSpinePort (layout E length central hc) k hk central (layout_root_unique E length central hc) w hw q hq

 theorem computed_spine_bridge (q : Piece k) (hq : q≠⟨central,⟨0,hk central⟩⟩) :
    (QuotientPacket.graph ((layout E length central hc).quotient k)
      (fun p => Fin (w p.1 p.2)) (fun _ => SimpleGraph.pathGraph _)
      ((layout E length central hc).packetPorts k w hw)).Adj
        ⟨(pieceEncoding E length central hc k hk).parent q,exitCoordinate E length central hc k hk w hw q hq⟩
        ⟨q,⟨0,hw q.1 q.2⟩⟩ := by
  have ha : (layout E length central hc).ParentAsymmetric :=
    rootedSkeleton_asymmetric E (fun e => length e+1) (fun e => Nat.succ_pos (length e))
      central ((packet_parent_none E length central).mpr hc)
  rw [← (layout E length central hc).pieces_eq_packetGraph k w ha hw]
  exact parentSpinePort_adj (layout E length central hc) k hk central (layout_root_unique E length central hc) w hw q hq

noncomputable def computedEntry (q : Piece k) (hq : q≠⟨central,⟨0,hk central⟩⟩) :
    Σx : Fin (w q.1 q.2),packetFiber E length positive central hc k w hw hsum V ⟨q,x⟩ :=
  ⟨⟨0,hw q.1 q.2⟩,packetFiberPort E length positive central hc k w hw hsum V parentPort childPort _ _
    (computed_spine_bridge E length central hc k hk w hw q hq).symm⟩

noncomputable def computedExit (q : Piece k) (hq : q≠⟨central,⟨0,hk central⟩⟩) :
    Σx : Fin (w ((pieceEncoding E length central hc k hk).parent q).1
      ((pieceEncoding E length central hc k hk).parent q).2),
      packetFiber E length positive central hc k w hw hsum V ⟨(pieceEncoding E length central hc k hk).parent q,x⟩ :=
  ⟨exitCoordinate E length central hc k hk w hw q hq,
    packetFiberPort E length positive central hc k w hw hsum V parentPort childPort _ _
      (computed_spine_bridge E length central hc k hk w hw q hq)⟩

 theorem computed_port_pair (q : Piece k) (hq : q≠⟨central,⟨0,hk central⟩⟩) :
    s((packetBridgePorts E length positive central hc k w hw hsum V parentPort childPort).left
        ((pieceEncoding E length central hc k hk).edge ⟨q,hq⟩),
      (packetBridgePorts E length positive central hc k w hw hsum V parentPort childPort).right
        ((pieceEncoding E length central hc k hk).edge ⟨q,hq⟩))=
    s((⟨(pieceEncoding E length central hc k hk).parent q,
      computedExit E length positive central hc k hk w hw hsum V parentPort childPort q hq⟩ :
      Σp,Σx : Fin (w p.1 p.2),packetFiber E length positive central hc k w hw hsum V ⟨p,x⟩),
      ⟨q,computedEntry E length positive central hc k hk w hw hsum V parentPort childPort q hq⟩) :=
  inflatedPorts_pair _ _ _ _ _ _ _ _ _
    (computed_spine_bridge E length central hc k hk w hw q hq)
    (piece_spine_port_pair E length central hc k hk w hw q hq)

end ExactPath.DecoratedSparse
