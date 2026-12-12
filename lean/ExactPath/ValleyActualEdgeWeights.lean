import ExactPath.ValleyWeightedSpineQuotient
import ExactPath.ValleyPatternWeights

namespace ExactPath.ValleyPattern.WeightedSpine
variable {V : Type} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
variable (P : Spine G) (hG : G.IsTree)

@[simp] theorem actualEdges_spine_val (i : Fin P.walk.length) :
    (actualEdges G P hG (.inl i)).val=P.walk.getVert i.val := by
  change P.vertexEquiv G hG (.inl i.castSucc)=_
  exact P.vertexEquiv_left G hG i.castSucc

@[simp] theorem actualEdges_arm_val (a : P.Off) :
    (actualEdges G P hG (.inr a)).val=a.val := rfl

@[simp] theorem actualParent_spine (i : Fin P.walk.length) :
    (actualEncoding G P hG).parent (actualEdges G P hG (.inl i)).val=
      P.walk.getVert (i.val+1) := by
  change coreIso G P hG
    (parent P.walk.length P.Off (P.attachmentIndex G hG)
      ((coreIso G P hG).symm ((coreIso G P hG) (.inl i.castSucc))))=_
  rw [(coreIso G P hG).symm_apply_apply]
  simp only [parent,Fin.val_castSucc,dif_pos i.isLt]
  exact P.vertexEquiv_left G hG ⟨i.val+1,by omega⟩

@[simp] theorem actualParent_arm (a : P.Off) :
    (actualEncoding G P hG).parent (actualEdges G P hG (.inr a)).val=
      P.attachment G a := by
  change coreIso G P hG
    (parent P.walk.length P.Off (P.attachmentIndex G hG)
      ((coreIso G P hG).symm ((coreIso G P hG) (.inr a))))=_
  rw [(coreIso G P hG).symm_apply_apply]
  change P.vertexEquiv G hG (.inl (P.attachmentIndex G hG a))=_
  rw [Spine.vertexEquiv_left,Spine.getVert_attachmentIndex]

@[simp] theorem actualEdge_spine (i : Fin P.walk.length) :
    ((actualEncoding G P hG).edge (actualEdges G P hG (.inl i))).val=
      s(P.walk.getVert i.val,P.walk.getVert (i.val+1)) := by
  change s((actualEncoding G P hG).parent _,_) = _
  rw [actualParent_spine,actualEdges_spine_val]
  exact Sym2.eq_swap

@[simp] theorem actualEdge_arm (a : P.Off) :
    ((actualEncoding G P hG).edge (actualEdges G P hG (.inr a))).val=
      s(a.val,P.attachment G a) := by
  change s((actualEncoding G P hG).parent _,_) = _
  rw [actualParent_arm,actualEdges_arm_val]
  exact Sym2.eq_swap

/-- The incoming and outgoing physical spine edges really are the two local
source guards at each actual junction. -/
theorem coordinate_guards (weight : Sym2 V → ℝ) (hg : P.Guards G weight)
    (a : P.Off) (hleft : 0<(P.attachmentIndex G hG a).val)
    (hright : (P.attachmentIndex G hG a).val<P.walk.length) :
    weight s(a.val,P.attachment G a)≤weight
      ((actualEncoding G P hG).edge (actualEdges G P hG (.inl
        ⟨(P.attachmentIndex G hG a).val-1,by omega⟩))).val ∧
    weight s(a.val,P.attachment G a)≤weight
      ((actualEncoding G P hG).edge (actualEdges G P hG (.inl
        ⟨(P.attachmentIndex G hG a).val,hright⟩))).val := by
  rw [actualEdge_spine,actualEdge_spine]
  have hprev : (P.attachmentIndex G hG a).val-1+1=(P.attachmentIndex G hG a).val := by omega
  simp only [Fin.val_mk,hprev]
  rw [Spine.getVert_attachmentIndex]
  constructor
  · rw [show s(P.walk.getVert ((P.attachmentIndex G hG a).val-1),P.attachment G a)=
        s(P.attachment G a,P.walk.getVert ((P.attachmentIndex G hG a).val-1)) from Sym2.eq_swap]
    apply hg a
    rw [← P.getVert_attachmentIndex G hG a]
    exact (P.spine_adj_iff G hG (P.attachmentIndex G hG a)
      ⟨(P.attachmentIndex G hG a).val-1,by omega⟩).mpr (Or.inr hprev)
  · apply hg a
    rw [← P.getVert_attachmentIndex G hG a]
    exact (P.spine_adj_iff G hG (P.attachmentIndex G hG a)
      ⟨(P.attachmentIndex G hG a).val+1,by omega⟩).mpr (Or.inl rfl)

end ExactPath.ValleyPattern.WeightedSpine
