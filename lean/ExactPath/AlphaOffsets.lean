import ExactPath.OneEdgeSubdivisionLabeling

/-! Explicit two-band offsets and exact even-tail laws. -/
namespace ExactPath
universe u
variable {V : Type u} {G : SimpleGraph V} {n : ℕ}

namespace AlphaLabeling

def low (f : AlphaLabeling G n) (v : V) : Prop := (f.label v).val<f.cut

instance (f : AlphaLabeling G n) (v : V) : Decidable (f.low v) :=
  inferInstanceAs (Decidable ((f.label v).val<f.cut))

def classSize (f : AlphaLabeling G n) (v : V) : ℕ :=
  if (f.label v).val<f.cut then f.cut else n+1-f.cut

def outward (f : AlphaLabeling G n) (v : V) : ℕ :=
  if (f.label v).val<f.cut then (f.label v).val else n-(f.label v).val

def inward (f : AlphaLabeling G n) (v : V) : ℕ :=
  f.classSize v-1-f.outward v

theorem outward_lt (f : AlphaLabeling G n) (v : V) : f.outward v<f.classSize v := by
  have := (f.label v).isLt
  have := f.cut_le
  dsimp [outward,classSize]
  split_ifs <;> omega

theorem outward_add_inward (f : AlphaLabeling G n) (v : V) :
    f.outward v+f.inward v+1=f.classSize v := by
  have := f.outward_lt v
  dsimp [inward]
  omega

@[simp] theorem complement_low (f : AlphaLabeling G n) (v : V) :
    f.complement.low v ↔ ¬f.low v := by
  change (Fin.revPerm (f.label v)).val<n+1-f.cut ↔ ¬(f.label v).val<f.cut
  rw [rev_value]
  have := (f.label v).isLt
  omega

@[simp] theorem complement_classSize (f : AlphaLabeling G n) (v : V) :
    f.complement.classSize v=f.classSize v := by
  have := (f.label v).isLt
  have := f.cut_le
  unfold classSize
  change (if (Fin.revPerm (f.label v)).val<n+1-f.cut then n+1-f.cut
    else n+1-(n+1-f.cut)) = _
  rw [rev_value]
  split_ifs <;> omega

@[simp] theorem complement_outward (f : AlphaLabeling G n) (v : V) :
    f.complement.outward v=f.outward v := by
  have := (f.label v).isLt
  unfold outward
  change (if (Fin.revPerm (f.label v)).val<n+1-f.cut
    then (Fin.revPerm (f.label v)).val else n-(Fin.revPerm (f.label v)).val) = _
  simp only [rev_value]
  split_ifs <;> omega

@[simp] theorem complement_inward (f : AlphaLabeling G n) (v : V) :
    f.complement.inward v=f.inward v := by simp [inward]

@[simp] theorem invertBands_low (f : AlphaLabeling G n) (v : V) :
    f.invertBands.low v ↔ f.low v := by
  unfold low
  rw [invertBands_label,invertBands_cut]
  have := (f.label v).isLt
  split_ifs <;> omega

@[simp] theorem invertBands_classSize (f : AlphaLabeling G n) (v : V) :
    f.invertBands.classSize v=f.classSize v := by
  unfold classSize
  rw [invertBands_label,invertBands_cut]
  have := (f.label v).isLt
  split_ifs <;> omega

@[simp] theorem invertBands_outward (f : AlphaLabeling G n) (v : V) :
    f.invertBands.outward v=f.inward v := by
  simp only [inward,outward,classSize]
  rw [invertBands_label,invertBands_cut]
  have := (f.label v).isLt
  have := f.cut_le
  split_ifs <;> omega

@[simp] theorem invertBands_inward (f : AlphaLabeling G n) (v : V) :
    f.invertBands.inward v=f.outward v := by
  unfold inward
  rw [invertBands_classSize,invertBands_outward]
  have := f.outward_add_inward v
  omega

@[simp] theorem pullback_low {W : Type*} {H : SimpleGraph W}
    (f : AlphaLabeling G n) (i : H ≃g G) (v : W) :
    (f.pullback i).low v ↔ f.low (i v) := Iff.rfl
@[simp] theorem pullback_outward {W : Type*} {H : SimpleGraph W}
    (f : AlphaLabeling G n) (i : H ≃g G) (v : W) :
    (f.pullback i).outward v=f.outward (i v) := rfl
@[simp] theorem pullback_inward {W : Type*} {H : SimpleGraph W}
    (f : AlphaLabeling G n) (i : H ≃g G) (v : W) :
    (f.pullback i).inward v=f.inward (i v) := rfl
@[simp] theorem pullback_classSize {W : Type*} {H : SimpleGraph W}
    (f : AlphaLabeling G n) (i : H ≃g G) (v : W) :
    (f.pullback i).classSize v=f.classSize (i v) := rfl

end AlphaLabeling
end ExactPath
