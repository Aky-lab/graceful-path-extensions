import ExactPath.ValleyPatternMinorSpine
import ExactPath.ValleyPatternWeightedContraction

/-! # Original pendant identities and local guards in induced minor components -/
namespace ExactPath.ValleyPattern
open ComponentQuotient
universe u v
section Iso
variable {V : Type u} {W : Type v} [Fintype V] [Fintype W]
variable (G : SimpleGraph V) (H : SimpleGraph W) [DecidableRel G.Adj] [DecidableRel H.Adj]
variable (P : Spine G) (e : G ≃g H)

noncomputable def Spine.mapIsoOff (w : (P.mapIso e).Off) : P.Off :=
  ⟨e.symm w.val,by
    intro hm
    apply w.property
    change w.val ∈ (P.walk.map e.toHom).support
    rw [SimpleGraph.Walk.support_map,List.mem_map]
    exact ⟨e.symm w.val,hm,e.apply_symm_apply w.val⟩⟩

 theorem Spine.mapIso_attachment (w : (P.mapIso e).Off) :
    e.symm ((P.mapIso e).attachment H w) = P.attachment G (P.mapIsoOff G H e w) := by
  apply P.neighbor_eq_attachment G (P.mapIsoOff G H e w)
  exact e.symm.map_rel_iff.mpr ((P.mapIso e).attachment_adj H w)
end Iso

variable {V : Type u} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
variable (P : Spine G) (F : Set (Sym2 V)) (c : Component G F) (hT : G.IsTree)
attribute [local instance] Classical.propDecidable
variable [Fintype (Fiber G F c)] [Fintype (Component G (OrderedPattern.internalEdges G F c))]

/-- Every displayed side arm in the actual induced component is literally an
old side arm, with the same original vertex and attachment. -/
theorem minor_pendant_inherited (w : (minorSpine G P F c hT).Off) :
    ∃ v : P.Off, v.val = w.val.val ∧
      P.attachment G v = ((minorSpine G P F c hT).attachment (componentGraph G F c) w).val := by
  let K := OrderedPattern.internalEdges G F c
  let hk := OrderedPattern.internalEdges_subset G F c
  let R := contractedSpine G P K hT hk
  let e := OrderedPattern.internalQuotientIso G F c hT
  let q : R.Off := R.mapIsoOff (quotient G K) (componentGraph G F c) e.symm w
  obtain ⟨v,hv,_⟩ := contracted_off_exists_unique G P K hT hk q.val q.property
  have hend := OrderedPattern.internalEdges_endpoints G F c hv.1
  let v' : Fiber G F c := ⟨v.val,hend.1⟩
  let a' : Fiber G F c := ⟨P.attachment G v,hend.2⟩
  have heval : e v' = e w.val := hv.2
  have heatt : e a' = e ((minorSpine G P F c hT).attachment (componentGraph G F c) w) := by
    have hmap := R.mapIso_attachment (quotient G K) (componentGraph G F c) e.symm w
    have hatt := contracted_attachment_eq G P K hT hk q v hv.1 hv.2
    exact hatt.symm.trans hmap.symm
  exact ⟨v,congrArg Subtype.val (e.injective heval),congrArg Subtype.val (e.injective heatt)⟩

/-- The actual local edge inequalities restrict to the induced component,
without requiring boundary guards that were cut away to remain present. -/
theorem minor_weighted_guards (weight : Sym2 V → ℝ) (hg : P.Guards G weight) :
    (minorSpine G P F c hT).Guards (componentGraph G F c)
      (fun edge => weight (edge.map Subtype.val)) := by
  intro w y hy
  obtain ⟨v,hv,ha⟩ := minor_pendant_inherited G P F c hT w
  change weight s(w.val.val,((minorSpine G P F c hT).attachment (componentGraph G F c) w).val) ≤
    weight s(((minorSpine G P F c hT).attachment (componentGraph G F c) w).val,y.val)
  rw [← hv,← ha]
  apply hg v y.val
  simpa only [ha] using hy

end ExactPath.ValleyPattern
