import ExactPath.ComponentSubdivisionTree

/-! # Exact coordinate bijections for disjoint fixed and fresh subdivisions -/
namespace ExactPath.ComponentAbsorption

/-- Fixed interiors and fresh interiors form one path's interior interval.
Fresh coordinates have one base-edge name, which is unique when they exist. -/
noncomputable def interiorEquiv (b n : ℕ) (hd : b=0 ∨ n=0) :
    (Fin b ⊕ (Σ _ : Fin (b+1),Fin n)) ≃ Fin (b+n) :=
  Equiv.ofBijective
    (fun x => match x with | .inl i => i.castAdd n | .inr ⟨_,j⟩ => j.natAdd b) (by
      constructor
      · intro x y h
        cases x with
        | inl i => cases y with
          | inl j => exact congrArg Sum.inl (Fin.ext (congrArg (fun z : Fin (b+n) => z.val) h))
          | inr y => have hh := congrArg Fin.val h; dsimp at hh; have := i.isLt; omega
        | inr x =>
          rcases x with ⟨t,i⟩
          cases y with
          | inl j => have hh := congrArg Fin.val h; dsimp at hh; have := j.isLt; omega
          | inr y =>
            rcases y with ⟨s,j⟩
            have hij : i=j := Fin.ext (by have hh := congrArg Fin.val h; dsimp at hh; omega)
            subst j
            have hb : b=0 := hd.resolve_right (by have := i.isLt; omega)
            subst b
            have hts : t=s := Fin.ext (by have := t.isLt; have := s.isLt; omega)
            subst s
            rfl
      · intro j
        by_cases hj : j.val<b
        · exact ⟨.inl ⟨j.val,hj⟩,Fin.ext rfl⟩
        · refine ⟨.inr ⟨0,⟨j.val-b,by have := j.isLt; omega⟩⟩,?_⟩
          apply Fin.ext
          dsimp
          omega)

@[simp] theorem interiorEquiv_left_val (b n : ℕ) (hd : b=0 ∨ n=0) (i : Fin b) :
    (interiorEquiv b n hd (.inl i)).val = i.val := rfl
@[simp] theorem interiorEquiv_right_val (b n : ℕ) (hd : b=0 ∨ n=0)
    (t : Fin (b+1)) (j : Fin n) :
    (interiorEquiv b n hd (.inr ⟨t,j⟩)).val = b+j.val := rfl

/-- The actual edge-segment indices also compose without duplicating any edge. -/
noncomputable def segmentEquiv (b n : ℕ) (hd : b=0 ∨ n=0) :
    (Σ _ : Fin (b+1),Fin (n+1)) ≃ Fin (b+n+1) :=
  Equiv.ofBijective (fun ⟨i,j⟩ => ⟨i.val+j.val,by
    rcases hd with h | h <;> have := i.isLt <;> have := j.isLt <;> omega⟩) (by
      constructor
      · rintro ⟨i,j⟩ ⟨t,s⟩ h
        have hh := congrArg Fin.val h
        dsimp at hh
        rcases hd with hb | hn
        · subst b
          have hit : i=t := Fin.ext (by have := i.isLt; have := t.isLt; omega)
          subst t
          have hjs : j=s := Fin.ext (by omega)
          subst s
          rfl
        · subst n
          have hjs : j=s := Fin.ext (by have := j.isLt; have := s.isLt; omega)
          subst s
          have hit : i=t := Fin.ext (by omega)
          subst t
          rfl
      · intro j
        rcases hd with hb | hn
        · subst b
          exact ⟨⟨0,⟨j.val,by simpa using j.isLt⟩⟩,Fin.ext (by simp)⟩
        · subst n
          exact ⟨⟨⟨j.val,by simpa using j.isLt⟩,0⟩,Fin.ext (by simp)⟩)

@[simp] theorem segmentEquiv_val (b n : ℕ) (hd : b=0 ∨ n=0)
    (i : Fin (b+1)) (j : Fin (n+1)) :
    (segmentEquiv b n hd ⟨i,j⟩).val=i.val+j.val := rfl

end ExactPath.ComponentAbsorption
