import ExactPath.DecoratedSparseCorrectedIso
import ExactPath.DecoratedSparseParity
import ExactPath.DecoratedSparseSeedBounds
import ExactPath.GeneralPacketSparseCompoundExports
import ExactPath.DecoratedSparseAllocation
import ExactPath.DecoratedContractionExports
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
    (childPort : ∀e : {i : I // i≠root},V e.val)



noncomputable local instance : Fintype (packetData E length).E :=
  inferInstanceAs (Fintype {i : I // i≠root})

include positive a conn in
/-- Sparse corrected lifting on the exact decorated source. Only original seed
parities are prescribed; ordinary one/two-vertex seeds and all bridge formulas
are constructed internally. -/
theorem corrected_decorated_graceful {h H : ℕ} {p : Fin (h+1) → ℕ}
    {d : Fin (Fintype.card {i : I // i≠root}) → ℤ}
    (g : GracefulLabeling ((layout E length central hc).quotient k) h)
    (R : CorrectedComparableBaseline (allocationName E length central hc k g) H p
      (namedGroupSize length central m) d)
    (hpbit : ∀i,p i≤1)
    (hparity : ∀i,(m i+1)%2=p (QuotientPacket.depth g (seedPiece central k hk i))%2)
    (C : ℕ) (hC : 2≤C) (hseed : ∀i,m i+1≤C)
    (hlarge : 100*(((h+1:ℕ):ℝ)+1)^2*((C:ℝ)+1)+
      200*((Fintype.card {i : I // i≠root}:ℝ)+1)^2*(∑j,|(d j:ℝ)|)≤(H/(h+1):ℕ)) :
    Graceful (graph E V G parentPort childPort length) := by
  classical
  let B := fun q => p (QuotientPacket.depth g q)
  let bit := parityBit k B
  let S := pieceSeed E central k V G m a conn parentPort childPort bit
  let EP := pieceEncoding E length central hc k (fun e => by have := hk e; omega)
  obtain ⟨t,hpt,hsize,_,hg⟩ := QuotientPacket.sparse_compound_lift_real g EP
    (fun q => (S q).Vertex) (fun q => (S q).graph) (fun q => (S q).edges)
    (fun q => (S q).alpha) (fun q => (S q).connected) (fun q => (S q).mark)
    (fixedExit E length central hc k hk V G m a conn parentPort childPort bit)
    R hpbit
    (pieceSeed_parity E central hc k hk V G m a conn parentPort childPort B (fun q => hpbit _) hparity)
    C (pieceSeed_bound E central k V G m a conn parentPort childPort bit C hC hseed)
    (layout_degree E length central hc k) hlarge
  exact (graceful_iso_iff (correctedReassembleIso E length positive central hc k hk V G m a conn parentPort childPort bit g R t hpt hsize)).mp hg

include positive a conn in
/-- Balanced alpha quotients give an alpha labeling of the same literal source,
with identical seed and corrected-size inputs. -/
theorem corrected_decorated_alpha {h H : ℕ} {p : Fin (h+1) → ℕ}
    {d : Fin (Fintype.card {i : I // i≠root}) → ℤ}
    (g : AlphaLabeling ((layout E length central hc).quotient k) h) (hmid : 2*g.cut=h+1)
    (R : CorrectedComparableBaseline (allocationName E length central hc k g.toGracefulLabeling) H p
      (namedGroupSize length central m) d)
    (hpbit : ∀i,p i≤1)
    (hparity : ∀i,(m i+1)%2=p (QuotientPacket.depth g.toGracefulLabeling (seedPiece central k hk i))%2)
    (C : ℕ) (hC : 2≤C) (hseed : ∀i,m i+1≤C)
    (hlarge : 100*(((h+1:ℕ):ℝ)+1)^2*((C:ℝ)+1)+
      200*((Fintype.card {i : I // i≠root}:ℝ)+1)^2*(∑j,|(d j:ℝ)|)≤(H/(h+1):ℕ)) :
    Alpha (graph E V G parentPort childPort length) := by
  classical
  let B := fun q => p (QuotientPacket.depth g.toGracefulLabeling q)
  let bit := parityBit k B
  let S := pieceSeed E central k V G m a conn parentPort childPort bit
  let EP := pieceEncoding E length central hc k (fun e => by have := hk e; omega)
  obtain ⟨t,hpt,hsize,_,hg⟩ := QuotientPacket.sparse_compound_alpha_lift_real g hmid EP
    (fun q => (S q).Vertex) (fun q => (S q).graph) (fun q => (S q).edges)
    (fun q => (S q).alpha) (fun q => (S q).connected) (fun q => (S q).mark)
    (fixedExit E length central hc k hk V G m a conn parentPort childPort bit)
    R hpbit
    (pieceSeed_parity E central hc k hk V G m a conn parentPort childPort B (fun q => hpbit _) hparity)
    C (pieceSeed_bound E central k V G m a conn parentPort childPort bit C hC hseed)
    (layout_degree E length central hc k) hlarge
  exact (alpha_iso_iff (correctedReassembleIso E length positive central hc k hk V G m a conn parentPort childPort bit g.toGracefulLabeling R t hpt hsize)).mp hg

end ExactPath.DecoratedSparse
