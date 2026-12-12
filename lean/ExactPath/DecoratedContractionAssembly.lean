import ExactPath.DecoratedContractionSpine
import ExactPath.DecoratedContractionReassembly

namespace ExactPath.DecoratedContraction
universe v
variable {I : Type} {Q : SimpleGraph I} {root : I}
    (E : RootedEdgeEncoding Q root) (length : {i : I // i≠root} → ℕ)
    (positive : ∀ e,0<length e) (central : {i : I // i≠root})
    (hc : E.parent central.val=root) (k : {i : I // i≠root} → ℕ)
    (w : ∀ e,Fin (k e) → ℕ) (hw : ∀ e i,0<w e i)
    (hsum : ∀ e,∑i,w e i=PacketContraction.centralLengths (packetData E length) central e)

noncomputable def expandedSpineIso :
    (PacketContraction.centralSkeleton (packetData E length) central
      ((packet_parent_none E length central).mpr hc)).pieces k w hw ≃g spine E length :=
  (PacketContraction.reassembleIso (packetData E length) central
    ((packet_parent_none E length central).mpr hc) k w hw hsum).trans (spineIso E length positive).symm

variable (V : I → Type v) (G : ∀ i,SimpleGraph (V i))
    (parentPort : ∀ e : {i : I // i≠root},V (E.parent e.val))
    (childPort : ∀ e : {i : I // i≠root},V e.val)

/-- Fully computed expanded graph: widths partition each actual connector;
only old seed endpoints are expanded into their original graphs. -/
noncomputable def expandedGraph :=
  inflate ((PacketContraction.centralSkeleton (packetData E length) central
      ((packet_parent_none E length central).mpr hc)).pieces k w hw)
    (fun x => sourceFiber V length (expandedSpineIso E length positive central hc k w hw hsum x))
    (fun x => sourceFiberGraph V G length (expandedSpineIso E length positive central hc k w hw hsum x))
    (fun x y h => sourcePort E V parentPort childPort length positive _ _
      ((expandedSpineIso E length positive central hc k w hw hsum).map_adj_iff.mpr h))

/-- Exact decorated reconstruction of the independently requested source graph.
There is no input representation, graph isomorphism or port-consistency oracle. -/
noncomputable def actualReassembleIso :
    expandedGraph E length positive central hc k w hw hsum V G parentPort childPort ≃g
      graph E V G parentPort childPort length :=
  (inflateIso (expandedSpineIso E length positive central hc k w hw hsum)
    (sourceFiber V length) (sourceFiberGraph V G length)
    (sourcePort E V parentPort childPort length positive)).trans
      (sourceIso E V G parentPort childPort length positive)

end ExactPath.DecoratedContraction
