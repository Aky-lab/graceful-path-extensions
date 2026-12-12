import ExactPath.DecoratedContractionCoordinates
import ExactPath.DecoratedContractionPacket

namespace ExactPath.DecoratedContraction
attribute [local instance] Classical.propDecidable
open PacketContraction
variable {I : Type} {Q : SimpleGraph I} {root : I}
    (E : RootedEdgeEncoding Q root) (length : {i : I // i≠root} → ℕ)
    (positive : ∀e,0<length e) (central : {i : I // i≠root}) (hc : E.parent central.val=root)
    (k : {i : I // i≠root} → ℕ) (w : ∀e,Fin (k e) → ℕ)
    (hw : ∀e i,0<w e i)
    (hsum : ∀e,∑i,w e i=centralLengths (packetData E length) central e)

 theorem packetSpine_eq_iff (x : Σp : Piece k,Fin (w p.1 p.2)) (y : SpineVertex length) :
    packetSpineIso E length positive central hc k w hw hsum x=y ↔
    reassembleIso (packetData E length) central ((packet_parent_none E length central).mpr hc)
      k w hw hsum x=spineVertexEquiv E length y := by
  change (spineVertexEquiv E length).symm _=y ↔ _
  exact (spineVertexEquiv E length).symm_apply_eq

 theorem packetSpine_root_iff (e : {i : I // i≠root}) (i : Fin (k e)) (x : Fin (w e i)) :
    packetSpineIso E length positive central hc k w hw hsum ⟨⟨e,i⟩,x⟩ =
      .inl ⟨root,PUnit.unit⟩ ↔ e=central ∧ i.val=0 ∧ x.val=0 := by
  rw [packetSpine_eq_iff,spineVertexEquiv_root]
  exact reassemble_root_iff _ _ _ _ _ _ _ _ _ _

 theorem packetSpine_child_iff (e f : {i : I // i≠root}) (i : Fin (k e)) (x : Fin (w e i)) :
    packetSpineIso E length positive central hc k w hw hsum ⟨⟨e,i⟩,x⟩ =
      .inl ⟨f.val,PUnit.unit⟩ ↔ e=f ∧ i.val+1=k e ∧ x.val+1=w e i := by
  rw [packetSpine_eq_iff,spineVertexEquiv_child]
  exact reassemble_child_iff _ _ _ _ _ _ _ _ _ _ _

 theorem packetSpine_internal_iff (e f : {i : I // i≠root}) (i : Fin (k e))
    (x : Fin (w e i)) (j : Fin (length f)) :
    packetSpineIso E length positive central hc k w hw hsum ⟨⟨e,i⟩,x⟩ =
      .inr ⟨f,j⟩ ↔ e=f ∧ packetPrefix (w e) i+x.val=j.val+(if f=central then 1 else 0) := by
  rw [packetSpine_eq_iff,spineVertexEquiv_internal]
  have hh := reassemble_position_iff (packetData E length) central ((packet_parent_none E length central).mpr hc)
      k w hw hsum e f i x j.castSucc
  convert hh using 1 <;> simp
  split_ifs <;> simp_all
  all_goals intro _; rfl

end ExactPath.DecoratedContraction
