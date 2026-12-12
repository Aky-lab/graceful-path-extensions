import ExactPath.ValleyPatternSpinePositions

/-! # Canonical valley lengths after extending actual spine endpoints -/
namespace ExactPath.ValleyPattern
universe u
variable {V : Type u} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
variable (P R : Spine G)
attribute [local instance] Classical.propDecidable

def extendedOff (v : P.Off) (hv : v.val ∉ R.walk.support) : R.Off := ⟨v.val,hv⟩

 theorem extended_attachment (v : P.Off) (hv : v.val ∉ R.walk.support) :
    R.attachment G (extendedOff G P R v hv) = P.attachment G v :=
  (R.neighbor_eq_attachment G (extendedOff G P R v hv) (P.attachment_adj G v)).symm

noncomputable def extendedArms : List P.Off → List R.Off
  | [] => []
  | v :: vs => if hv : v.val ∉ R.walk.support
    then extendedOff G P R v hv :: extendedArms vs else extendedArms vs

 theorem mem_extendedArms (arms : List P.Off) (c : R.Off) :
    c ∈ extendedArms G P R arms ↔
      ∃ v ∈ arms, ∃ hv : v.val ∉ R.walk.support, extendedOff G P R v hv = c := by
  induction arms with
  | nil => simp [extendedArms]
  | cons v vs ih =>
    by_cases hv : v.val ∉ R.walk.support
    · simp only [extendedArms,dif_pos hv,List.mem_cons]
      constructor
      · rintro (hc | hc)
        · exact ⟨v,Or.inl rfl,hv,hc.symm⟩
        · obtain ⟨w,hw,hk,he⟩ := ih.mp hc
          exact ⟨w,Or.inr hw,hk,he⟩
      · rintro ⟨w,hw,hk,he⟩
        rcases hw with rfl | hw
        · exact Or.inl he.symm
        · exact Or.inr (ih.mpr ⟨w,hw,hk,he⟩)
    · simp only [extendedArms,dif_neg hv]
      constructor
      · intro hc
        obtain ⟨w,hw,hk,he⟩ := ih.mp hc
        exact ⟨w,List.mem_cons_of_mem v hw,hk,he⟩
      · rintro ⟨w,hw,hk,he⟩
        rcases List.mem_cons.mp hw with rfl | hw
        · exact (hv hk).elim
        · exact ih.mpr ⟨w,hw,hk,he⟩

 theorem extendedArms_complete (hsub : P.walk.support.Sublist R.walk.support)
    (arms : List P.Off) (full : ∀ v, v ∈ arms) (c : R.Off) : c ∈ extendedArms G P R arms := by
  let v : P.Off := ⟨c.val,fun h => c.property (hsub.subset h)⟩
  exact (mem_extendedArms G P R arms c).mpr ⟨v,full v,c.property,rfl⟩

 theorem extendedArms_weights (arms : List P.Off) (weight : Sym2 V → ℝ) :
    (extendedArms G P R arms).map (fun c => weight s(c.val,R.attachment G c)) =
      (arms.filter (fun v => decide (v.val ∉ R.walk.support))).map
        (fun v => weight s(v.val,P.attachment G v)) := by
  induction arms with
  | nil => rfl
  | cons v vs ih =>
    by_cases hv : v.val ∉ R.walk.support
    · rw [extendedArms,dif_pos hv,List.map_cons,ih]
      have hb : decide (v.val ∉ R.walk.support) = true := decide_eq_true hv
      simp only [List.filter_cons,hb,ite_true,List.map_cons]
      rw [extended_attachment]
      rfl
    · simp [extendedArms,hv,ih]

 theorem extendedArms_ordered (hT : G.IsTree) (hsub : P.walk.support.Sublist R.walk.support)
    (arms : List P.Off) (hp : arms.Pairwise
      (fun v w => (P.attachmentIndex G hT v).val < (P.attachmentIndex G hT w).val)) :
    (extendedArms G P R arms).Pairwise
      (fun c d => (R.attachmentIndex G hT c).val < (R.attachmentIndex G hT d).val) := by
  induction arms with
  | nil => simp [extendedArms]
  | cons v vs ih =>
    obtain ⟨hh,ht⟩ := List.pairwise_cons.mp hp
    by_cases hv : v.val ∉ R.walk.support
    · rw [extendedArms,dif_pos hv,List.pairwise_cons]
      refine ⟨?_,ih ht⟩
      intro c hc
      obtain ⟨w,hw,hkw,rfl⟩ := (mem_extendedArms G P R vs c).mp hc
      exact extended_arm_order G P hT R hsub v w _ _
        (extended_attachment G P R v hv).symm (extended_attachment G P R w hkw).symm (hh w hw)
    · rw [extendedArms,dif_neg hv]
      exact ih ht

/-- Endpoint normalization preserves guards on every surviving actual arm. -/
theorem extended_weighted_guards (hsub : P.walk.support.Sublist R.walk.support)
    (weight : Sym2 V → ℝ) (hg : P.Guards G weight) : R.Guards G weight := by
  intro w y hy
  let v : P.Off := ⟨w.val,fun h => w.property (hsub.subset h)⟩
  have he := extended_attachment G P R v w.property
  change R.attachment G w = P.attachment G v at he
  change weight s(w.val,R.attachment G w) ≤ weight s(R.attachment G w,y)
  rw [he]
  exact hg v y (he ▸ hy)

/-- Extending endpoints and discarding the consumed arms preserves the valley
in the final canonical leaf-to-leaf order. -/
theorem extended_canonical_valley (hT : G.IsTree) (hsub : P.walk.support.Sublist R.walk.support)
    (hlen : 0 < R.walk.length) (hl : G.degree R.left = 1) (hr : G.degree R.right = 1)
    (hdeg : ∀ x, G.degree x ≤ 3) (arms : List P.Off) (full : ∀ v, v ∈ arms)
    (ordered : arms.Pairwise (fun v w => (P.attachmentIndex G hT v).val < (P.attachmentIndex G hT w).val))
    (weight : Sym2 V → ℝ)
    (hv : RealValleyList (arms.map (fun v => weight s(v.val,P.attachment G v)))) :
    RealValleyList ((canonicalArms G R hT hlen hl hr hdeg).map (fun c => weight s(c.val,R.attachment G c))) := by
  have he := canonicalArms_unique G R hT hlen hl hr hdeg (extendedArms G P R arms)
    (extendedArms_complete G P R hsub arms full) (extendedArms_ordered G P R hT hsub arms ordered)
  rw [← he,extendedArms_weights]
  exact hv.sublist (List.filter_sublist.map _)

end ExactPath.ValleyPattern
