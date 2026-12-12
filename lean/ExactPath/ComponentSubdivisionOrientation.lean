import ExactPath.ComponentSubdivisionTree

/-! # Orientation changes preserve every original vertex and source edge -/
namespace ExactPath.ComponentSubdivision
attribute [local instance] Classical.propDecidable
universe u
variable {V : Type u} (G : SimpleGraph V) (O P : Orientation G) (k : G.edgeSet → ℕ)

 theorem orientation_cases (e : G.edgeSet) :
    (O.left e=P.left e ∧ O.right e=P.right e) ∨
      (O.left e=P.right e ∧ O.right e=P.left e) :=
  Sym2.eq_iff.mp ((O.endpoints e).trans (P.endpoints e).symm)

 theorem orientation_left_ne_right (e : G.edgeSet) : O.left e ≠ O.right e := by
  have h : G.Adj (O.left e) (O.right e) := by
    change s(O.left e,O.right e) ∈ G.edgeSet
    rw [O.endpoints]
    exact e.property
  exact h.ne

noncomputable def orientationVertexEquiv : Vertex G k ≃ Vertex G k := by
  classical
  let flip : Vertex G k → Vertex G k := fun x => match x with
    | .inl v => .inl v
    | .inr ⟨e,j⟩ => .inr ⟨e,if O.left e=P.left e then j else j.rev⟩
  refine { toFun := flip, invFun := flip, left_inv := ?_, right_inv := ?_ }
  all_goals
    intro x
    cases x with
    | inl x => rfl
    | inr x => rcases x with ⟨e,j⟩; dsimp [flip]; split_ifs <;> simp

@[simp] theorem orientationVertexEquiv_old (v : V) :
    orientationVertexEquiv G O P k (.inl v)=.inl v := rfl

@[simp] theorem orientationVertexEquiv_internal (e : G.edgeSet) (j : Fin (k e)) :
    orientationVertexEquiv G O P k (.inr ⟨e,j⟩) =
      .inr ⟨e,if O.left e=P.left e then j else j.rev⟩ := by
  classical
  rfl

 theorem orientation_old_internal_adj (v : V) (e : G.edgeSet) (j : Fin (k e)) :
    (graph G P k).Adj (orientationVertexEquiv G O P k (.inl v))
      (orientationVertexEquiv G O P k (.inr ⟨e,j⟩)) ↔
    (graph G O k).Adj (.inl v) (.inr ⟨e,j⟩) := by
  classical
  rw [orientationVertexEquiv_old,orientationVertexEquiv_internal]
  by_cases he : O.left e=P.left e
  · rw [if_pos he]
    have hr : O.right e=P.right e := by
      rcases orientation_cases G O P e with h | h
      · exact h.2
      · exact False.elim (orientation_left_ne_right G P e (he.symm.trans h.1))
    change ((v=P.left e ∧ j.val=0) ∨ (v=P.right e ∧ j.val+1=k e)) ↔ _
    rw [← he,← hr]
    rfl
  · rw [if_neg he]
    obtain ⟨hl,hr⟩ := (orientation_cases G O P e).resolve_left (fun h => he h.1)
    change ((v=P.left e ∧ j.rev.val=0) ∨ (v=P.right e ∧ j.rev.val+1=k e)) ↔ _
    have h0 : j.rev.val=0 ↔ j.val+1=k e := by
      simp only [Fin.val_rev]; have := j.isLt; omega
    have h1 : j.rev.val+1=k e ↔ j.val=0 := by
      simp only [Fin.val_rev]; have := j.isLt; omega
    rw [h0,h1,← hl,← hr]
    exact or_comm

/-- Reversing only the interior coordinates of oppositely oriented source edges
identifies the two literal subdivisions. All original vertices stay fixed. -/
noncomputable def orientationIso : graph G O k ≃g graph G P k where
  toEquiv := orientationVertexEquiv G O P k
  map_rel_iff' := by
    classical
    intro x y
    cases x with
    | inl x => cases y with
      | inl y => rfl
      | inr y => exact orientation_old_internal_adj G O P k x y.1 y.2
    | inr x => cases y with
      | inl y =>
        rw [(graph G P k).adj_comm,(graph G O k).adj_comm]
        exact orientation_old_internal_adj G O P k y x.1 x.2
      | inr y =>
        rcases x with ⟨e,i⟩
        rcases y with ⟨f,j⟩
        rw [orientationVertexEquiv_internal,orientationVertexEquiv_internal]
        by_cases hef : e=f
        · subst f
          by_cases he : O.left e=P.left e
          · simp only [if_pos he]; rfl
          · simp only [if_neg he]
            change (e=e ∧ (i.rev.val+1=j.rev.val ∨ j.rev.val+1=i.rev.val)) ↔
              (e=e ∧ (i.val+1=j.val ∨ j.val+1=i.val))
            simp only [Fin.val_rev,true_and]
            have := i.isLt
            have := j.isLt
            omega
        · change (e=f ∧ _) ↔ (e=f ∧ _)
          simp only [hef,false_and]

@[simp] theorem orientationIso_old (v : V) : orientationIso G O P k (.inl v)=.inl v := rfl

end ExactPath.ComponentSubdivision
