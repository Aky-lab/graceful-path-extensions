import ExactPath.TipGapSeparationInventory

namespace ExactPath.TipGap.Finite
open RegularGap
universe u v

theorem JointAt.transport {V : Type u} {W : Type v} {G : SimpleGraph V}
    {H : SimpleGraph W} {n : ℕ} (f : GracefulLabeling G n) (e : G ≃g H)
    (r : V) (x y : Fin (n+3)) (h : JointAt f r x y) :
    JointAt (f.pullback e.symm) (e r) x y := by
  obtain ⟨J,hJ⟩ := h
  let e1 := bridgeGraphCongr e (RelIso.refl (⊥ : SimpleGraph (Fin 1)).Adj) r 0
  let e2 := bridgeGraphCongr e1 (RelIso.refl (⊥ : SimpleGraph (Fin 1)).Adj) (.inr 0) 0
  refine ⟨J.pullback e2.symm,?_⟩
  intro v
  rcases v with (v|v)|v <;>
    simp [GracefulLabeling.pullback,e1,e2,bridgeGraphCongr,sumRanks,hJ] <;> rfl

theorem encoded_joint_literal {n : ℕ} {p : ParentCode n} (hp : GoodParent p)
    (r : Fin (n+1)) (f : GracefulLabeling (codeGraph p) n) (x y : Fin (n+3))
    (H : GracefulLabeling (codeGraph (finalCode p r)) (n+2))
    (hH : ∀ v, (H.label v).val=jointNat f.label x y v) : JointAt f r x y := by
  refine ⟨H.pullback (secondAppendIso hp r),?_⟩
  intro v
  rcases v with (v|v)|v
  · change (H.label (secondAppendIso hp r (.inl (.inl v)))).val = _
    rw [secondAppendIso_old,appendGraphIso_old,hH]
    simp [jointNat,sumRanks]
  · fin_cases v
    change (H.label (secondAppendIso hp r (.inl (.inr 0)))).val = _
    rw [secondAppendIso_old,appendGraphIso_new,hH]
    simp [jointNat,sumRanks]
  · fin_cases v
    change (H.label (secondAppendIso hp r (.inr 0))).val = _
    rw [secondAppendIso_new,hH]
    simp [jointNat,sumRanks]

end ExactPath.TipGap.Finite
