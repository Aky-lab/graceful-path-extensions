import ExactPath.DecoratedSparsePacket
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
    (childPort : ∀e : {i : I // i≠root},V e.val) (bit : Piece k → Bool)


noncomputable def correctedReassembleIso {h H : ℕ} {p : Fin (h+1) → ℕ}
    {d : Fin (Fintype.card {i : I // i≠root}) → ℤ}
    (g : GracefulLabeling ((layout E length central hc).quotient k) h)
    (R : CorrectedComparableBaseline (allocationName E length central hc k g) H p
      (namedGroupSize length central m) d)
    (t : Piece k → ℕ) (hp : ∀p,0<2*t p)
    (hsize : ∀p,(pieceSeed E central k V G m a conn parentPort childPort bit p).edges+2*t p+1=
      R.lower (QuotientPacket.depth g p)+R.upper (QuotientPacket.depth g p)) :
    liftedGraph E length central hc k hk V G m a conn parentPort childPort bit t hp ≃g
      graph E V G parentPort childPort length := by
  let width := fun e i => compoundSize E central k V G m a conn parentPort childPort bit t ⟨e,i⟩
  let w := physicalWidth E central k V G m a conn parentPort childPort bit t
  have hw : ∀e i,0<w e i := physicalWidth_positive E central hc k hk V G m a conn parentPort childPort bit t
  have hex : ∀e i,seedExcess central k (fun j => m j+1) e i<width e i := by
    intro e i
    exact Nat.sub_pos_iff_lt.mp (hw e i)
  have hg : ∀e,(∑i,width e i)=length e+(m e.val+1)+(if e=central then m root+1 else 0) := by
    intro e
    calc
      _ = ∑i,(R.lower (QuotientPacket.depth g (⟨e,i⟩ : Piece k))+R.upper (QuotientPacket.depth g (⟨e,i⟩ : Piece k))) := by
        apply Finset.sum_congr rfl
        intro i hi
        exact hsize ⟨e,i⟩
      _ = _ := corrected_group_total E length central hc k g m R e
  exact liftedReassembleIso E length positive central hc k hk V G m a conn parentPort childPort bit t w hw
    (fun _ _ => rfl) (normalized_group_sum E length central k hk m width hex hg) hp

end ExactPath.DecoratedSparse
