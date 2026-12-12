import ExactPath.ValleyTrunkFlatGraph

namespace ExactPath.ValleyPattern
universe u v

/-- Relabel the actual arm fibers, retaining their exact positions and sizes. -/
noncomputable def flatSpineReindex {A : Type u} {B : Type v} (total : ℕ)
    (siteA sideA : A → ℕ) (siteB sideB : B → ℕ) (e : A ≃ B)
    (hsite : ∀ a, siteA a = siteB (e a)) (hside : ∀ a, sideA a = sideB (e a)) :
    flatSpineGraph total A siteA sideA ≃g flatSpineGraph total B siteB sideB where
  toEquiv := Equiv.sumCongr (Equiv.refl _)
    (Equiv.sigmaCongr e (fun a => finCongr (hside a)))
  map_rel_iff' := by
    intro x y
    cases x with
    | inl i =>
      cases y with
      | inl j => rfl
      | inr a =>
        change (i.val=siteB (e a.1) ∧ a.2.val=0) ↔
          (i.val=siteA a.1 ∧ a.2.val=0)
        rw [hsite]
    | inr a =>
      cases y with
      | inl i =>
        change (i.val=siteB (e a.1) ∧ a.2.val=0) ↔
          (i.val=siteA a.1 ∧ a.2.val=0)
        rw [hsite]
      | inr b =>
        change (e a.1=e b.1 ∧ (a.2.val+1=b.2.val ∨ b.2.val+1=a.2.val)) ↔
          (a.1=b.1 ∧ (a.2.val+1=b.2.val ∨ b.2.val+1=a.2.val))
        rw [e.injective.eq_iff]

/-- Equal physical spine totals require only a cast of the spine coordinate,
without altering any pendant vertex. -/
noncomputable def flatSpineTotal {A : Type u} {total total' : ℕ}
    (h : total=total') (site side : A → ℕ) :
    flatSpineGraph total A site side ≃g flatSpineGraph total' A site side := by
  subst total'
  exact SimpleGraph.Iso.refl

end ExactPath.ValleyPattern
