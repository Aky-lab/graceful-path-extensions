import ExactPath.ValleyPatternRetainedArms

/-! # Strict left-to-right ordering of the retained actual side-arm list -/
namespace ExactPath.ValleyPattern
open ComponentQuotient
universe u
variable {V : Type u} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
variable (P : Spine G) (K : Set (Sym2 V)) (hT : G.IsTree) (hK : K ⊆ G.edgeSet)
attribute [local instance] Classical.propDecidable

 theorem retainedArms_pairwise (arms : List P.Off) (R : P.Off → P.Off → Prop)
    (S : (contractedSpine G P K hT hK).Off → (contractedSpine G P K hT hK).Off → Prop)
    (hp : arms.Pairwise R)
    (hm : ∀ v w (hv : s(v.val,P.attachment G v) ∈ K)
      (hw : s(w.val,P.attachment G w) ∈ K), R v w →
      S (retainedOff G P K hT hK v hv) (retainedOff G P K hT hK w hw)) :
    (retainedArms G P K hT hK arms).Pairwise S := by
  induction arms with
  | nil => simp [retainedArms]
  | cons v vs ih =>
    obtain ⟨hh,ht⟩ := List.pairwise_cons.mp hp
    by_cases hv : s(v.val,P.attachment G v) ∈ K
    · rw [retainedArms,dif_pos hv,List.pairwise_cons]
      refine ⟨?_,ih ht⟩
      intro c hc
      obtain ⟨w,hw,hkw,rfl⟩ := (mem_retainedArms G P K hT hK vs c).mp hc
      exact hm v w hv hkw (hh w hw)
    · rw [retainedArms,dif_neg hv]
      exact ih ht

variable [Fintype (Component G K)]

 theorem retainedOff_strict_order (v w : P.Off)
    (hv : s(v.val,P.attachment G v) ∈ K) (hw : s(w.val,P.attachment G w) ∈ K)
    (keep : ∀ y, G.Adj (P.attachment G v) y → s(P.attachment G v,y) ∈ K)
    (horder : (P.attachmentIndex G hT v).val < (P.attachmentIndex G hT w).val) :
    ((contractedSpine G P K hT hK).attachmentIndex (quotient G K) (quotient_isTree G K hT hK)
      (retainedOff G P K hT hK v hv)).val <
    ((contractedSpine G P K hT hK).attachmentIndex (quotient G K) (quotient_isTree G K hT hK)
      (retainedOff G P K hT hK w hw)).val := by
  rw [contracted_attachmentIndex_eq_rank G P K hT hK _ v hv rfl,
    contracted_attachmentIndex_eq_rank G P K hT hK _ w hw rfl]
  apply retainedRank_strict G K hT.isAcyclic hK P.walk horder
  rw [P.getVert_attachmentIndex,P.getVert_attachmentIndex]
  apply retained_junctions_separate G K keep
  intro he
  have hvb := (P.attachmentIndex G hT v).isLt
  have hwb := (P.attachmentIndex G hT w).isLt
  have hvi : (P.attachmentIndex G hT v).val ≤ P.walk.length := by omega
  have hwi : (P.attachmentIndex G hT w).val ≤ P.walk.length := by omega
  have hi := P.simple.getVert_injOn hvi hwi
    (show P.walk.getVert (P.attachmentIndex G hT v).val =
      P.walk.getVert (P.attachmentIndex G hT w).val by
      simpa only [P.getVert_attachmentIndex] using he)
  omega

/-- Filtering the actual source arm list preserves its strict geometric order,
not merely the order of its numerical side lengths. -/
theorem retainedArms_ordered (arms : List P.Off)
    (hp : arms.Pairwise (fun v w => (P.attachmentIndex G hT v).val < (P.attachmentIndex G hT w).val))
    (keep : ∀ v : P.Off, s(v.val,P.attachment G v) ∈ K →
      ∀ y, G.Adj (P.attachment G v) y → s(P.attachment G v,y) ∈ K) :
    (retainedArms G P K hT hK arms).Pairwise (fun c d =>
      ((contractedSpine G P K hT hK).attachmentIndex (quotient G K) (quotient_isTree G K hT hK) c).val <
      ((contractedSpine G P K hT hK).attachmentIndex (quotient G K) (quotient_isTree G K hT hK) d).val) :=
  retainedArms_pairwise G P K hT hK arms _ _ hp
    (fun v w hv hw horder => retainedOff_strict_order G P K hT hK v w hv hw (keep v hv) horder)

end ExactPath.ValleyPattern
