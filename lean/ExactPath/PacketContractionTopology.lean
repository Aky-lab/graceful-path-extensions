import ExactPath.OrderedBranchSubdivisionPaths
import ExactPath.QuotientPacketGraph
import Mathlib.Algebra.BigOperators.Fin

namespace ExactPath.PacketContraction

/-- Size-free attachment data for disjoint oriented path groups. `false`
is the first endpoint and `true` the last endpoint of the parent group. -/
structure Skeleton where
  Group : Type
  parent : Group → Option (Group × Bool)
  parent_ne : ∀ e f b, parent e = some (f,b) → e ≠ f

namespace Skeleton

def atEnd {n : ℕ} (x : Fin n) (b : Bool) : Prop :=
  if b then x.val+1=n else x.val=0

/-- This graph definition is independent of any target graph or isomorphism.
It consists precisely of group path edges and the size-free endpoint links. -/
def graph (S : Skeleton) (n : S.Group → ℕ) : SimpleGraph (Σ e, Fin (n e)) where
  Adj x y :=
    (x.1=y.1 ∧ (x.2.val+1=y.2.val ∨ y.2.val+1=x.2.val)) ∨
    (∃ b, S.parent y.1=some (x.1,b) ∧ atEnd x.2 b ∧ y.2.val=0) ∨
    (∃ b, S.parent x.1=some (y.1,b) ∧ atEnd y.2 b ∧ x.2.val=0)
  symm := by
    intro x y h
    rcases h with ⟨h,h'⟩ | h | h
    · exact Or.inl ⟨h.symm,h'.symm⟩
    · exact Or.inr (Or.inr h)
    · exact Or.inr (Or.inl h)
  loopless := ⟨by
    intro x h
    rcases h with ⟨_,h⟩ | ⟨b,h,_⟩ | ⟨b,h,_⟩
    · omega
    · exact S.parent_ne _ _ _ h rfl
    · exact S.parent_ne _ _ _ h rfl⟩

/-- The contracted graph and its ports are fixed by piece counts alone. -/
def quotient (S : Skeleton) (k : S.Group → ℕ) := S.graph k

@[simp] theorem quotient_order (S : Skeleton) [Fintype S.Group] (k : S.Group → ℕ) :
    Nat.card (Σ e, Fin (k e)) = ∑ e, k e := by
  rw [Nat.card_sigma]
  simp

end Skeleton

/-- Absorb the root into the distinguished central edge. The root's other
children attach to the first central endpoint; all other attachments use the
last endpoint of the parent edge. No lengths enter this construction. -/
noncomputable def centralSkeleton (D : OrderedBranchPacketData) (c : D.E)
    (hc : D.parent c=none) : Skeleton := by
  classical
  exact {
    Group := D.E
    parent := fun e => if e=c then none else
      some (match D.parent e with | none => (c,false) | some f => (f,true))
    parent_ne := by
      classical
      intro e f b h
      by_cases he : e=c
      · simp [he] at h
      · simp only [he, if_false, Option.some.injEq] at h
        cases hp : D.parent e with
        | none => simp only [hp, Prod.mk.injEq] at h; exact h.1 ▸ he
        | some p =>
          simp only [hp, Prod.mk.injEq] at h
          intro hef
          have hpe : p=e := h.1.trans hef.symm
          exact D.parent_ne e (hpe ▸ hp) }

end ExactPath.PacketContraction
