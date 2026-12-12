import ExactPath.DecoratedContractionAssembly
import ExactPath.DecoratedContractionRegroup

namespace ExactPath.DecoratedContraction
universe v
variable {I : Type} {Q : SimpleGraph I} {root : I}
    (E : RootedEdgeEncoding Q root) (length : {i : I // i≠root} → ℕ)
    (positive : ∀ e,0<length e) (central : {i : I // i≠root})
    (hc : E.parent central.val=root) (k : {i : I // i≠root} → ℕ)
    (w : ∀ e,Fin (k e) → ℕ) (hw : ∀ e i,0<w e i)
    (hsum : ∀ e,∑i,w e i=PacketContraction.centralLengths (packetData E length) central e)

noncomputable abbrev layout := PacketContraction.centralSkeleton (packetData E length) central
  ((packet_parent_none E length central).mpr hc)

noncomputable def packetSpineIso :
    QuotientPacket.graph ((layout E length central hc).quotient k)
      (fun p => Fin (w p.1 p.2)) (fun _ => SimpleGraph.pathGraph _)
      ((layout E length central hc).packetPorts k w hw) ≃g spine E length where
  toEquiv := (expandedSpineIso E length positive central hc k w hw hsum).toEquiv
  map_rel_iff' := by
    intro x y
    have ha : (layout E length central hc).ParentAsymmetric :=
      PacketContraction.rootedSkeleton_asymmetric E (fun e => length e+1) (fun e => Nat.succ_pos (length e))
        central ((packet_parent_none E length central).mpr hc)
    change (spine E length).Adj (expandedSpineIso E length positive central hc k w hw hsum x)
      (expandedSpineIso E length positive central hc k w hw hsum y) ↔ _
    rw [(expandedSpineIso E length positive central hc k w hw hsum).map_adj_iff]
    rw [(layout E length central hc).pieces_eq_packetGraph k w ha hw]

variable (V : I → Type v) (G : ∀ i,SimpleGraph (V i))
    (parentPort : ∀ e : {i : I // i≠root},V (E.parent e.val))
    (childPort : ∀ e : {i : I // i≠root},V e.val)

noncomputable abbrev packetFiber (z : Σp : Piece k,Fin (w p.1 p.2)) :=
  sourceFiber V length (packetSpineIso E length positive central hc k w hw hsum z)
noncomputable abbrev packetFiberGraph (z : Σp : Piece k,Fin (w p.1 p.2)) :=
  sourceFiberGraph V G length (packetSpineIso E length positive central hc k w hw hsum z)
noncomputable abbrev packetFiberPort (x y : Σp : Piece k,Fin (w p.1 p.2))
    (h : (QuotientPacket.graph ((layout E length central hc).quotient k)
      (fun p => Fin (w p.1 p.2)) (fun _ => SimpleGraph.pathGraph _)
      ((layout E length central hc).packetPorts k w hw)).Adj x y) :=
  sourcePort E V parentPort childPort length positive _ _
    ((packetSpineIso E length positive central hc k w hw hsum).map_adj_iff.mpr h)

noncomputable abbrev packetPieceGraph := innerInflation ((layout E length central hc).quotient k)
  (fun p => Fin (w p.1 p.2)) (fun _ => SimpleGraph.pathGraph _)
  ((layout E length central hc).packetPorts k w hw)
  (packetFiber E length positive central hc k w hw hsum V)
  (packetFiberGraph E length positive central hc k w hw hsum V G)
  (packetFiberPort E length positive central hc k w hw hsum V parentPort childPort)

noncomputable abbrev packetBridgePorts := inflatedPorts ((layout E length central hc).quotient k)
  (fun p => Fin (w p.1 p.2)) (fun _ => SimpleGraph.pathGraph _)
  ((layout E length central hc).packetPorts k w hw)
  (packetFiber E length positive central hc k w hw hsum V)
  (packetFiberPort E length positive central hc k w hw hsum V parentPort childPort)

/-- Provider-free reconstruction as an actual quotient-packet graph. Its
component fibers and every bridge port are derived from original seed IDs,
requested connector lengths and the consecutive positive piece widths. -/
noncomputable def packetReassembleIso :
    QuotientPacket.graph ((layout E length central hc).quotient k)
      (fun p => Σx : Fin (w p.1 p.2),packetFiber E length positive central hc k w hw hsum V ⟨p,x⟩)
      (packetPieceGraph E length positive central hc k w hw hsum V G parentPort childPort)
      (packetBridgePorts E length positive central hc k w hw hsum V parentPort childPort) ≃g
      graph E V G parentPort childPort length :=
  (regroupIso ((layout E length central hc).quotient k) _ _ _ _ _ _).trans
    ((inflateIso (packetSpineIso E length positive central hc k w hw hsum)
      (sourceFiber V length) (sourceFiberGraph V G length)
      (sourcePort E V parentPort childPort length positive)).trans
        (sourceIso E V G parentPort childPort length positive))

end ExactPath.DecoratedContraction
