import ExactPath.ValleyPatternPathOrder
import ExactPath.ValleyPatternGuardContraction

/-! # Actual surviving arm positions retain their source order -/
namespace ExactPath.ValleyPattern
open ComponentQuotient
universe u
variable {V : Type u} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
variable (P : Spine G) (K : Set (Sym2 V)) (hT : G.IsTree) (hK : K ⊆ G.edgeSet)
variable [Fintype (Component G K)]
attribute [local instance] Classical.propDecidable

/-- The position of each surviving pendant is computed by counting the actual
retained spine edges before its original attachment. -/
theorem contracted_attachmentIndex_eq_rank
    (c : (contractedSpine G P K hT hK).Off) (v : P.Off)
    (hv : s(v.val,P.attachment G v) ∈ K) (he : componentOf G K v.val = c.val) :
    ((contractedSpine G P K hT hK).attachmentIndex (quotient G K)
      (quotient_isTree G K hT hK) c).val =
      retainedRank G K P.walk (P.attachmentIndex G hT v).val := by
  let R := contractedSpine G P K hT hK
  have hsource : (P.attachmentIndex G hT v).val ≤ P.walk.length := by
    have hh := (P.attachmentIndex G hT v).isLt
    omega
  have htarget : (R.attachmentIndex (quotient G K) (quotient_isTree G K hT hK) c).val ≤ R.walk.length := by
    have hh := (R.attachmentIndex (quotient G K) (quotient_isTree G K hT hK) c).isLt
    omega
  apply R.simple.getVert_injOn htarget
    (retainedRank_le_length G K hT.isAcyclic hK P.walk hsource)
  rw [R.getVert_attachmentIndex]
  rw [contracted_attachment_eq G P K hT hK c v hv he]
  change componentOf G K (P.attachment G v) =
    (contractWalk G K hT.isAcyclic hK P.walk).getVert _
  rw [contractWalk_getVert,P.getVert_attachmentIndex]

/-- Actual arm coordinates are weakly order-preserved under every contraction,
independently of any labeling or numerical approximation. -/
theorem contracted_arm_order
    (c d : (contractedSpine G P K hT hK).Off) (v w : P.Off)
    (hv : s(v.val,P.attachment G v) ∈ K) (hw : s(w.val,P.attachment G w) ∈ K)
    (hc : componentOf G K v.val = c.val) (hd : componentOf G K w.val = d.val)
    (horder : (P.attachmentIndex G hT v).val ≤ (P.attachmentIndex G hT w).val) :
    ((contractedSpine G P K hT hK).attachmentIndex (quotient G K)
      (quotient_isTree G K hT hK) c).val ≤
    ((contractedSpine G P K hT hK).attachmentIndex (quotient G K)
      (quotient_isTree G K hT hK) d).val := by
  rw [contracted_attachmentIndex_eq_rank G P K hT hK c v hv hc,
    contracted_attachmentIndex_eq_rank G P K hT hK d w hw hd]
  exact retainedRank_monotone G K P.walk horder

end ExactPath.ValleyPattern
