import ExactPath.ValleyPatternCanonicalArms
import ExactPath.ValleyPatternNormalize

/-! # Actual spine positions under endpoint extension -/
namespace ExactPath.ValleyPattern
universe u
variable {V : Type u} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
variable (P : Spine G) (hT : G.IsTree)

/-- The actual path index of a source vertex; off-spine vertices receive zero.
Only the proved on-spine equations are used in order arguments. -/
noncomputable def Spine.position (x : V) : ℕ :=
  match (P.vertexEquiv G hT).symm x with
  | .inl i => i.val
  | .inr _ => 0

@[simp] theorem Spine.position_getVert (i : Fin (P.walk.length+1)) :
    P.position G hT (P.walk.getVert i.val) = i.val := by
  have hh : (P.vertexEquiv G hT).symm (P.walk.getVert i.val) = Sum.inl i := by
    simpa only [P.vertexEquiv_left] using (P.vertexEquiv G hT).symm_apply_apply (Sum.inl i)
  simp only [Spine.position,hh]

@[simp] theorem Spine.position_attachment (v : P.Off) :
    P.position G hT (P.attachment G v) = (P.attachmentIndex G hT v).val := by
  rw [← P.getVert_attachmentIndex G hT v]
  exact P.position_getVert G hT _

/-- Actual path indices are strictly ordered along the support list. -/
theorem Spine.support_position_pairwise :
    P.walk.support.Pairwise (fun x y => P.position G hT x < P.position G hT y) := by
  rw [List.pairwise_iff_getElem]
  intro i j hi hj hij
  rw [P.walk.support_getElem_eq_getVert,P.walk.support_getElem_eq_getVert]
  have hi' : i < P.walk.length+1 := by simpa using hi
  have hj' : j < P.walk.length+1 := by simpa using hj
  simpa only [P.position_getVert G hT ⟨i,hi'⟩,P.position_getVert G hT ⟨j,hj'⟩] using hij

/-- Extending a displayed spine preserves the strict order of all its original
positions. This applies to both endpoint additions in normalization. -/
theorem position_order_of_support_sublist (R : Spine G)
    (hsub : P.walk.support.Sublist R.walk.support)
    (i j : Fin (P.walk.length+1)) (hij : i.val < j.val) :
    R.position G hT (P.walk.getVert i.val) < R.position G hT (P.walk.getVert j.val) := by
  have hh := (R.support_position_pairwise G hT).sublist hsub
  have hi : i.val < P.walk.support.length := by simpa using i.isLt
  have hj : j.val < P.walk.support.length := by simpa using j.isLt
  have hr := (List.pairwise_iff_getElem.mp hh) i.val j.val hi hj hij
  simpa only [P.walk.support_getElem_eq_getVert] using hr

/-- Remaining actual arms of an extended spine retain their old relative
order, via the original support sublist rather than an assumed order map. -/
theorem extended_arm_order (R : Spine G)
    (hsub : P.walk.support.Sublist R.walk.support)
    (v w : P.Off) (c d : R.Off)
    (hv : P.attachment G v = R.attachment G c)
    (hw : P.attachment G w = R.attachment G d)
    (horder : (P.attachmentIndex G hT v).val < (P.attachmentIndex G hT w).val) :
    (R.attachmentIndex G hT c).val < (R.attachmentIndex G hT d).val := by
  have hh := position_order_of_support_sublist G P hT R hsub
    (P.attachmentIndex G hT v) (P.attachmentIndex G hT w) horder
  simpa only [P.getVert_attachmentIndex,hv,hw,R.position_attachment] using hh

end ExactPath.ValleyPattern
