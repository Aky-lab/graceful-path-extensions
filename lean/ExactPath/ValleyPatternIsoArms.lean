import ExactPath.ValleyPatternMinorWeights

/-! # Exact side-arm list transport through proved graph isomorphisms -/
namespace ExactPath.ValleyPattern
universe u v
variable {V : Type u} {W : Type v} [Fintype V] [Fintype W]
variable (G : SimpleGraph V) (H : SimpleGraph W) [DecidableRel G.Adj] [DecidableRel H.Adj]
variable (P : Spine G) (e : G ≃g H)

noncomputable def Spine.mapOff (v : P.Off) : (P.mapIso e).Off :=
  ⟨e v.val,by
    intro hh
    change e v.val ∈ (P.walk.map e.toHom).support at hh
    rw [SimpleGraph.Walk.support_map,List.mem_map] at hh
    obtain ⟨x,hx,he⟩ := hh
    exact v.property ((e.injective he) ▸ hx)⟩

noncomputable def Spine.offEquiv : P.Off ≃ (P.mapIso e).Off :=
  Equiv.ofBijective (P.mapOff G H e) ⟨by
    intro v w h
    exact Subtype.ext (e.injective (congrArg Subtype.val h)),by
    intro w
    exact ⟨P.mapIsoOff G H e w,Subtype.ext (e.apply_symm_apply w.val)⟩⟩

 theorem Spine.mapOff_attachment (v : P.Off) :
    (P.mapIso e).attachment H (P.mapOff G H e v) = e (P.attachment G v) := by
  apply Eq.symm
  exact (P.mapIso e).neighbor_eq_attachment H (P.mapOff G H e v)
    (e.map_rel_iff.mpr (P.attachment_adj G v))

 theorem Spine.mapOff_attachmentIndex (hG : G.IsTree) (hH : H.IsTree) (v : P.Off) :
    ((P.mapIso e).attachmentIndex H hH (P.mapOff G H e v)).val =
      (P.attachmentIndex G hG v).val := by
  let R := P.mapIso e
  have ha : (R.attachmentIndex H hH (P.mapOff G H e v)).val ≤ R.walk.length := by
    have := (R.attachmentIndex H hH (P.mapOff G H e v)).isLt
    omega
  have hb : (P.attachmentIndex G hG v).val ≤ R.walk.length := by
    have hh := (P.attachmentIndex G hG v).isLt
    simpa only [R,Spine.mapIso,SimpleGraph.Walk.length_map] using Nat.le_of_lt_succ hh
  apply R.simple.getVert_injOn ha hb
  rw [R.getVert_attachmentIndex,P.mapOff_attachment G H e]
  change e (P.attachment G v) = (P.walk.map e.toHom).getVert _
  rw [SimpleGraph.Walk.getVert_map,P.getVert_attachmentIndex]
  rfl

 theorem mapOff_list_complete (arms : List P.Off) (full : ∀ v, v ∈ arms)
    (w : (P.mapIso e).Off) : w ∈ arms.map (P.mapOff G H e) := by
  obtain ⟨v,rfl⟩ := (P.offEquiv G H e).surjective w
  exact List.mem_map.mpr ⟨v,full v,rfl⟩

 theorem mapOff_list_ordered (hG : G.IsTree) (hH : H.IsTree) (arms : List P.Off)
    (ordered : arms.Pairwise (fun v w =>
      (P.attachmentIndex G hG v).val < (P.attachmentIndex G hG w).val)) :
    (arms.map (P.mapOff G H e)).Pairwise (fun v w =>
      ((P.mapIso e).attachmentIndex H hH v).val < ((P.mapIso e).attachmentIndex H hH w).val) := by
  simpa only [List.pairwise_map,P.mapOff_attachmentIndex G H e hG hH] using ordered

 theorem mapOff_list_weights (arms : List P.Off) (source : Sym2 V → ℝ) (target : Sym2 W → ℝ)
    (weights : ∀ x y, G.Adj x y → target s(e x,e y) = source s(x,y)) :
    (arms.map (P.mapOff G H e)).map (fun w => target s(w.val,(P.mapIso e).attachment H w)) =
      arms.map (fun v => source s(v.val,P.attachment G v)) := by
  rw [List.map_map]
  apply List.map_congr_left
  intro v hv
  change target s(e v.val,(P.mapIso e).attachment H (P.mapOff G H e v)) = _
  rw [P.mapOff_attachment G H e v]
  exact weights v.val (P.attachment G v) (P.attachment_adj G v)

end ExactPath.ValleyPattern
