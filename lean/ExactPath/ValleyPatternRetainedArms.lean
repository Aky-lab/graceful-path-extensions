import ExactPath.ValleyPatternWeightedContraction
import ExactPath.ValleyLimits

/-! # The actual retained arm sequence and its valley lengths -/
namespace ExactPath.ValleyPattern
open ComponentQuotient
universe u
variable {V : Type u} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
variable (P : Spine G) (K : Set (Sym2 V)) (hT : G.IsTree) (hK : K ⊆ G.edgeSet)
attribute [local instance] Classical.propDecidable

/-- A retained original pendant is an actual off-spine quotient vertex. -/
def retainedOff (v : P.Off) (hv : s(v.val,P.attachment G v) ∈ K) :
    (contractedSpine G P K hT hK).Off :=
  ⟨componentOf G K v.val,by
    intro hh
    obtain ⟨x,hx,he⟩ := (mem_contractedSpine_support G P K hT hK _).mp hh
    exact retained_pendant_not_spine G P K v hv hx he.symm⟩

noncomputable def retainedArms : List P.Off → List (contractedSpine G P K hT hK).Off
  | [] => []
  | v :: vs => if hv : s(v.val,P.attachment G v) ∈ K
    then retainedOff G P K hT hK v hv :: retainedArms vs else retainedArms vs

 theorem mem_retainedArms (arms : List P.Off) (c : (contractedSpine G P K hT hK).Off) :
    c ∈ retainedArms G P K hT hK arms ↔
      ∃ v ∈ arms, ∃ hv : s(v.val,P.attachment G v) ∈ K, retainedOff G P K hT hK v hv = c := by
  induction arms with
  | nil => simp [retainedArms]
  | cons v vs ih =>
    by_cases hv : s(v.val,P.attachment G v) ∈ K
    · simp only [retainedArms,dif_pos hv,List.mem_cons]
      constructor
      · rintro (hc | hc)
        · exact ⟨v,Or.inl rfl,hv,hc.symm⟩
        · obtain ⟨w,hw,hk,he⟩ := ih.mp hc
          exact ⟨w,Or.inr hw,hk,he⟩
      · rintro ⟨w,hw,hk,he⟩
        rcases hw with rfl | hw
        · exact Or.inl he.symm
        · exact Or.inr (ih.mpr ⟨w,hw,hk,he⟩)
    · simp only [retainedArms,dif_neg hv]
      constructor
      · intro hc
        obtain ⟨w,hw,hk,he⟩ := ih.mp hc
        exact ⟨w,List.mem_cons_of_mem v hw,hk,he⟩
      · rintro ⟨w,hw,hk,he⟩
        rcases List.mem_cons.mp hw with rfl | hw
        · exact (hv hk).elim
        · exact ih.mpr ⟨w,hw,hk,he⟩

/-- Full source arm lists yield full actual quotient arm lists. -/
theorem retainedArms_complete (arms : List P.Off) (full : ∀ v, v ∈ arms)
    (c : (contractedSpine G P K hT hK).Off) : c ∈ retainedArms G P K hT hK arms := by
  obtain ⟨v,hv,_⟩ := contracted_off_exists_unique G P K hT hK c.val c.property
  exact (mem_retainedArms G P K hT hK arms c).mpr ⟨v,full v,hv.1,Subtype.ext hv.2⟩

/-- The ordered actual quotient side lengths are exactly the original side
lengths with contracted entries deleted. -/
theorem retainedArms_weights (arms : List P.Off) (weight : Sym2 V → ℝ) :
    (retainedArms G P K hT hK arms).map (fun c =>
      quotientRawWeight G K hT.isAcyclic hK weight
        s(c.val,(contractedSpine G P K hT hK).attachment (quotient G K) c)) =
    (arms.filter (fun v => decide (s(v.val,P.attachment G v) ∈ K))).map
      (fun v => weight s(v.val,P.attachment G v)) := by
  induction arms with
  | nil => rfl
  | cons v vs ih =>
    by_cases hv : s(v.val,P.attachment G v) ∈ K
    · rw [retainedArms,dif_pos hv,List.map_cons,ih]
      simp only [List.filter_cons,hv,decide_true,ite_true,List.map_cons]
      congr 1
      rw [contracted_attachment_eq G P K hT hK (retainedOff G P K hT hK v hv) v hv rfl]
      exact quotientRawWeight_selected G K hT.isAcyclic hK weight hv
    · simp [retainedArms,hv,ih]

/-- The valley condition survives on the actual quotient arms, with their
actual transported edge lengths, not on an abstract replacement sequence. -/
theorem retainedArms_valley (arms : List P.Off) (weight : Sym2 V → ℝ)
    (hv : RealValleyList (arms.map (fun v => weight s(v.val,P.attachment G v)))) :
    RealValleyList ((retainedArms G P K hT hK arms).map (fun c =>
      quotientRawWeight G K hT.isAcyclic hK weight
        s(c.val,(contractedSpine G P K hT hK).attachment (quotient G K) c))) := by
  rw [retainedArms_weights]
  exact hv.sublist (List.filter_sublist.map _)

end ExactPath.ValleyPattern
