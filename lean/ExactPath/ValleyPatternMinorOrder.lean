import ExactPath.ValleyPatternIsoArms
import ExactPath.ValleyPatternRetainedOrder

/-! # Exact ordered arm lists in actual induced minor components -/
namespace ExactPath.ValleyPattern
open ComponentQuotient
universe u
variable {V : Type u} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
variable (P : Spine G) (F : Set (Sym2 V)) (c : Component G F) (hT : G.IsTree)
attribute [local instance] Classical.propDecidable
variable [Fintype (Fiber G F c)] [Fintype (Component G (OrderedPattern.internalEdges G F c))]

 theorem minor_retainedOff_order (v w : P.Off)
    (hv : s(v.val,P.attachment G v) ∈ OrderedPattern.internalEdges G F c)
    (hw : s(w.val,P.attachment G w) ∈ OrderedPattern.internalEdges G F c)
    (horder : (P.attachmentIndex G hT v).val < (P.attachmentIndex G hT w).val) :
    let K := OrderedPattern.internalEdges G F c
    let hk := OrderedPattern.internalEdges_subset G F c
    let R := contractedSpine G P K hT hk
    (R.attachmentIndex (quotient G K) (quotient_isTree G K hT hk) (retainedOff G P K hT hk v hv)).val <
    (R.attachmentIndex (quotient G K) (quotient_isTree G K hT hk) (retainedOff G P K hT hk w hw)).val := by
  dsimp only
  rw [contracted_attachmentIndex_eq_rank G P _ hT _ _ v hv rfl,
    contracted_attachmentIndex_eq_rank G P _ hT _ _ w hw rfl]
  apply retainedRank_strict G (OrderedPattern.internalEdges G F c) hT.isAcyclic
    (OrderedPattern.internalEdges_subset G F c) P.walk horder
  rw [P.getVert_attachmentIndex,P.getVert_attachmentIndex]
  intro he
  have hvm := (OrderedPattern.internalEdges_endpoints G F c hv).2
  have hwm := (OrderedPattern.internalEdges_endpoints G F c hw).2
  have hi : (⟨P.attachment G v,hvm⟩ : Fiber G F c) = ⟨P.attachment G w,hwm⟩ :=
    (OrderedPattern.internalVertex_bijective G F c hT).1 he
  have ha := congrArg Subtype.val hi
  have hvb : (P.attachmentIndex G hT v).val ≤ P.walk.length := Nat.le_of_lt_succ (P.attachmentIndex G hT v).isLt
  have hwb : (P.attachmentIndex G hT w).val ≤ P.walk.length := Nat.le_of_lt_succ (P.attachmentIndex G hT w).isLt
  have hj := P.simple.getVert_injOn hvb hwb (by simpa only [P.getVert_attachmentIndex] using ha)
  omega

noncomputable def minorArms (arms : List P.Off) : List (minorSpine G P F c hT).Off :=
  (retainedArms G P (OrderedPattern.internalEdges G F c) hT (OrderedPattern.internalEdges_subset G F c) arms).map
    ((contractedSpine G P (OrderedPattern.internalEdges G F c) hT (OrderedPattern.internalEdges_subset G F c)).mapOff
      (quotient G (OrderedPattern.internalEdges G F c)) (componentGraph G F c)
      (OrderedPattern.internalQuotientIso G F c hT).symm)

 theorem minorArms_complete (arms : List P.Off) (full : ∀ v, v ∈ arms)
    (w : (minorSpine G P F c hT).Off) : w ∈ minorArms G P F c hT arms :=
  mapOff_list_complete _ _ _ _ _ (retainedArms_complete G P _ hT _ arms full) w

 theorem minorArms_ordered (arms : List P.Off)
    (ordered : arms.Pairwise (fun v w => (P.attachmentIndex G hT v).val < (P.attachmentIndex G hT w).val)) :
    (minorArms G P F c hT arms).Pairwise (fun v w =>
      ((minorSpine G P F c hT).attachmentIndex (componentGraph G F c)
        (componentGraph_isTree G F hT.isAcyclic c) v).val <
      ((minorSpine G P F c hT).attachmentIndex (componentGraph G F c)
        (componentGraph_isTree G F hT.isAcyclic c) w).val) := by
  apply mapOff_list_ordered
  apply retainedArms_pairwise G P _ hT _ arms _ _ ordered
  exact fun v w hv hw horder => minor_retainedOff_order G P F c hT v w hv hw horder

 theorem internal_iso_weights (weight : Sym2 V → ℝ)
    (q r : Component G (OrderedPattern.internalEdges G F c))
    (hqr : (quotient G (OrderedPattern.internalEdges G F c)).Adj q r) :
    weight s(((OrderedPattern.internalQuotientIso G F c hT).symm q).val,
      ((OrderedPattern.internalQuotientIso G F c hT).symm r).val) =
    quotientRawWeight G (OrderedPattern.internalEdges G F c) hT.isAcyclic
      (OrderedPattern.internalEdges_subset G F c) weight s(q,r) := by
  let e := OrderedPattern.internalQuotientIso G F c hT
  let x := e.symm q
  let y := e.symm r
  have hxy : (componentGraph G F c).Adj x y := e.symm.map_rel_iff.mpr hqr
  have hs : s(x.val,y.val) ∈ OrderedPattern.internalEdges G F c := ⟨s(x,y),hxy,rfl⟩
  have hx : componentOf G (OrderedPattern.internalEdges G F c) x.val = q := e.apply_symm_apply q
  have hy : componentOf G (OrderedPattern.internalEdges G F c) y.val = r := e.apply_symm_apply r
  have hh := quotientRawWeight_selected G _ hT.isAcyclic (OrderedPattern.internalEdges_subset G F c) weight hs
  rw [hx,hy] at hh
  exact hh.symm

/-- The displayed minor-component arm sequence is a literal subsequence of
old arm lengths, in the inherited actual geometric order. -/
theorem minorArms_valley (arms : List P.Off) (weight : Sym2 V → ℝ)
    (hv : RealValleyList (arms.map (fun v => weight s(v.val,P.attachment G v)))) :
    RealValleyList ((minorArms G P F c hT arms).map (fun w =>
      weight s(w.val.val,((minorSpine G P F c hT).attachment (componentGraph G F c) w).val))) := by
  let K := OrderedPattern.internalEdges G F c
  let hk := OrderedPattern.internalEdges_subset G F c
  let R := contractedSpine G P K hT hk
  let e := OrderedPattern.internalQuotientIso G F c hT
  have hh := mapOff_list_weights (quotient G K) (componentGraph G F c) R e.symm
    (retainedArms G P K hT hk arms) (quotientRawWeight G K hT.isAcyclic hk weight)
    (fun edge => weight (edge.map Subtype.val)) (internal_iso_weights G F c hT weight)
  exact hh.symm ▸ retainedArms_valley G P K hT hk arms weight hv

end ExactPath.ValleyPattern
