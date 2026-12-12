import ExactPath.DecoratedContractionEndPieces
import ExactPath.DecoratedContractionOrdinary
import ExactPath.DecoratedContractionBounds
import ExactPath.DecoratedContractionComponentMap

namespace ExactPath.DecoratedContraction
open PacketContraction
attribute [local instance] Classical.propDecidable

/-- A concrete local graph together with its proved identification with the
computed component. This is an output, never a premise of reconstruction. -/
structure PiecePresentation {A : Type} (H : SimpleGraph A) where
  Vertex : Type
  graph : SimpleGraph Vertex
  iso : H ≃g graph

variable {I : Type} {Q : SimpleGraph I} {root : I}
    (E : RootedEdgeEncoding Q root) (length : {i : I // i≠root} → ℕ)
    (positive : ∀e,0<length e) (central : {i : I // i≠root}) (hc : E.parent central.val=root)
    (k : {i : I // i≠root} → ℕ) (hk : ∀e,3≤k e) (w : ∀e,Fin (k e) → ℕ)
    (hw : ∀e i,0<w e i)
    (hsum : ∀e,∑i,w e i=centralLengths (packetData E length) central e)
    (V : I → Type) (G : ∀i,SimpleGraph (V i))
    (parentPort : ∀e : {i : I // i≠root},V (E.parent e.val))
    (childPort : ∀e : {i : I // i≠root},V e.val)

/-- Last pieces contain their original child seed, the first central piece
contains the root seed, and every other piece is an ordinary path. All sizes
and interval bounds are derived from the actual positive group partition. -/
noncomputable def piecePresentation (p : Piece k) :
    PiecePresentation (packetPieceGraph E length positive central hc k w hw hsum V G parentPort childPort p) := by
  rcases p with ⟨e,i⟩
  by_cases hl : i.val+1=k e
  · exact ⟨V e.val ⊕ Fin (w e i-1),pendantGraph (G e.val) (childPort e) (w e i-1),
      childComponentIso E length positive central hc k hk w hw hsum V G parentPort childPort e i hl
        (terminal_tail_bound E length central k w hw hsum hk e i)⟩
  · by_cases hf : e=central ∧ i.val=0
    · obtain ⟨he,hi⟩ := hf
      subst e
      exact ⟨V (E.parent central.val) ⊕ Fin (w central i-1),
        pendantGraph (G (E.parent central.val)) (parentPort central) (w central i-1),
        parentComponentIso E length positive central hc k hk w hw hsum V G parentPort childPort i hi
          (terminal_tail_bound E length central k w hw hsum hk central i)⟩
    · let start := packetPrefix (w e) i-(if e=central then 1 else 0)
      have hs : start+(if e=central then 1 else 0)=packetPrefix (w e) i :=
        Nat.sub_add_cancel (ordinary_prefix_lower central k w hw e i hf)
      exact ⟨Fin (w e i),SimpleGraph.pathGraph (w e i),
        ordinaryComponentIso E length positive central hc k w hw hsum V G parentPort childPort e i hf hl start hs
          (ordinary_interval_bound E length central k w hw hsum e i hf hl)⟩

noncomputable abbrev mixedVertex (p : Piece k) :=
  (piecePresentation E length positive central hc k hk w hw hsum V G parentPort childPort p).Vertex

noncomputable abbrev mixedComponent (p : Piece k) :=
  (piecePresentation E length positive central hc k hk w hw hsum V G parentPort childPort p).graph

/-- Bridge endpoints are computed from the original incidence ports and the
source-ID-preserving local identifications, not supplied as a consistency oracle. -/
noncomputable def mixedPorts :=
  (packetBridgePorts E length positive central hc k w hw hsum V parentPort childPort).map
    (fun p => (piecePresentation E length positive central hc k hk w hw hsum V G parentPort childPort p).iso)

noncomputable def mixedGraph :=
  QuotientPacket.graph ((layout E length central hc).quotient k)
    (mixedVertex E length positive central hc k hk w hw hsum V G parentPort childPort)
    (mixedComponent E length positive central hc k hk w hw hsum V G parentPort childPort)
    (mixedPorts E length positive central hc k hk w hw hsum V G parentPort childPort)

/-- Exact assembly of the original seed components joined by the requested
connector paths from actual terminal compounds and ordinary path pieces. -/
noncomputable def mixedReassembleIso :
    mixedGraph E length positive central hc k hk w hw hsum V G parentPort childPort ≃g
      graph E V G parentPort childPort length :=
  (componentIso ((layout E length central hc).quotient k) _ _ _ _
    (packetBridgePorts E length positive central hc k w hw hsum V parentPort childPort)
    (fun p => (piecePresentation E length positive central hc k hk w hw hsum V G parentPort childPort p).iso)).symm.trans
    (packetReassembleIso E length positive central hc k w hw hsum V G parentPort childPort)

end ExactPath.DecoratedContraction
