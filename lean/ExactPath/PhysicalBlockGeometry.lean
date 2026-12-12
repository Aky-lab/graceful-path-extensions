import ExactPath.NestedPacketPacking
import Mathlib.Data.Fintype.EquivFin

/-! Physical even blocks and their unique nondistinguished owners. -/
namespace ExactPath.NestedPacket

/-- Vacancy index `t` means the vacancy after the `t+1` innermost pieces.
The value is the owner's depth minus one. -/
def evenBlockOwner {h : ℕ} (t : Fin h) : Fin h :=
  ⟨if 2*(t.val+1) < h+1 then 2*t.val+1 else 2*h-2*t.val-2, by
    have := t.isLt
    split_ifs <;> omega⟩

theorem evenBlockOwner_injective {h : ℕ} : Function.Injective (@evenBlockOwner h) := by
  intro t u he
  have ht := t.isLt
  have hu := u.isLt
  have hv := congrArg Fin.val he
  dsimp [evenBlockOwner] at hv
  apply Fin.ext
  split_ifs at hv <;> omega

/-- The physical even blocks biject with the noncentral pieces. -/
noncomputable def evenBlockOwnerEquiv (h : ℕ) : Fin h ≃ Fin h :=
  Equiv.ofBijective evenBlockOwner
    ((Finite.injective_iff_bijective).mp evenBlockOwner_injective)

@[simp] theorem evenBlockOwnerEquiv_apply {h : ℕ} (t : Fin h) :
    evenBlockOwnerEquiv h t = evenBlockOwner t := rfl

/-- The owning block is either at the owner's depth or its physical mirror. -/
theorem evenBlockOwner_position {h : ℕ} (t : Fin h) :
    2*(t.val+1) = (evenBlockOwner t).succ.val ∨
    2*(t.val+1) + (evenBlockOwner t).succ.val = 2*(h+1)-1 := by
  have ht := t.isLt
  simp only [Fin.val_succ]
  dsimp [evenBlockOwner]
  split_ifs <;> omega

/-- A piece owns exactly one even block, independently of its band widths. -/
theorem evenBlockOwner_even_iff {h : ℕ} (t : Fin h) :
    (evenBlockOwner t).succ.val % 2 = 0 ↔ 2*(t.val+1)<h+1 := by
  have ht := t.isLt
  simp only [Fin.val_succ]
  dsimp [evenBlockOwner]
  split_ifs <;> omega

theorem evenBlockOwner_unique {h : ℕ} (t : Fin h) (i : Fin h)
    (hi : 2*(t.val+1) = i.succ.val ∨
      2*(t.val+1)+i.succ.val = 2*(h+1)-1) : evenBlockOwner t = i := by
  have ht := t.isLt
  have hi' := i.isLt
  apply Fin.ext
  dsimp [evenBlockOwner]
  simp only [Fin.val_succ] at hi
  split_ifs <;> omega

/-- Palette vacancy assignment for each noncentral piece. `Fin.rev` changes
innermost-count indexing into the outer-to-inner cut indexing of the palette. -/
noncomputable def physicalVacancyAssignment (h : ℕ) : Fin h ≃ Fin h :=
  (evenBlockOwnerEquiv h).symm.trans Fin.revPerm

@[simp] theorem physicalVacancyAssignment_owner {h : ℕ} (t : Fin h) :
    physicalVacancyAssignment h (evenBlockOwner t) = t.rev := by
  change Fin.revPerm ((evenBlockOwnerEquiv h).symm (evenBlockOwnerEquiv h t)) = _
  exact congrArg Fin.revPerm ((evenBlockOwnerEquiv h).symm_apply_apply t)

end ExactPath.NestedPacket
