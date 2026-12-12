import ExactPath.ClassIndexChainTrunk

/-! Flat coordinates of a subdivided spine and its actual pendant paths.
The spine has `total` edges. Each side fiber has precisely `side a` new
vertices; fiber position zero is adjacent to spine position `site a`.
-/
namespace ExactPath.ValleyPattern
universe u

abbrev FlatSpineVertex (total : ℕ) (A : Type u) (side : A → ℕ) :=
  Fin (total+1) ⊕ (Σ a : A, Fin (side a))

/-- Actual weighted caterpillar coordinates, excluding each junction from
its pendant fiber and including both endpoints of the spine. -/
def flatSpineGraph (total : ℕ) (A : Type u) (site side : A → ℕ) :
    SimpleGraph (FlatSpineVertex total A side) where
  Adj x y := match x,y with
    | .inl i,.inl j => i.val+1=j.val ∨ j.val+1=i.val
    | .inl i,.inr a => i.val=site a.1 ∧ a.2.val=0
    | .inr a,.inl i => i.val=site a.1 ∧ a.2.val=0
    | .inr a,.inr b => a.1=b.1 ∧ (a.2.val+1=b.2.val ∨ b.2.val+1=a.2.val)
  symm := by
    intro x y h
    cases x <;> cases y
    · exact h.symm
    · exact h
    · exact h
    · exact ⟨h.1.symm,h.2.symm⟩
  loopless := ⟨by
    intro x
    cases x with
    | inl i => simp
    | inr a => simp⟩

end ExactPath.ValleyPattern
