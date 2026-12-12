import ExactPath.ValleyTrunkFlatGraph
import ExactPath.RootedEdgeEncoding

/-! A canonical incoming-edge orientation of an actual spine with pendants,
rooted at its right endpoint. -/
namespace ExactPath.ValleyPattern.WeightedSpine
universe u
variable (n : ℕ) (A : Type u) (attach : A → Fin (n+1))

abbrev CoreVertex := Fin (n+1) ⊕ A

def coreGraph : SimpleGraph (CoreVertex n A) where
  Adj x y := match x,y with
    | .inl i,.inl j => i.val+1=j.val ∨ j.val+1=i.val
    | .inl i,.inr a => i=attach a
    | .inr a,.inl i => i=attach a
    | .inr _,.inr _ => False
  symm := by intro x y h; cases x <;> cases y; exact h.symm; exact h; exact h; exact h
  loopless := ⟨by intro x; cases x <;> simp⟩

noncomputable def parent : CoreVertex n A → CoreVertex n A
  | .inl i => if h : i.val<n then .inl ⟨i.val+1,by omega⟩ else .inl (Fin.last n)
  | .inr a => .inl (attach a)

noncomputable def rank [Fintype A] : CoreVertex n A → ℕ
  | .inl i => n-i.val
  | .inr a => n+1+(Fintype.equivFin A a).val

 theorem rank_injective [Fintype A] : Function.Injective (rank n A) := by
  intro x y h
  cases x with
  | inl i => cases y with
    | inl j => apply congrArg Sum.inl; apply Fin.ext; dsimp [rank] at h; have := i.isLt; have := j.isLt; omega
    | inr b => dsimp [rank] at h; omega
  | inr a => cases y with
    | inl j => dsimp [rank] at h; omega
    | inr b =>
      apply congrArg Sum.inr
      apply (Fintype.equivFin A).injective
      apply Fin.ext
      dsimp [rank] at h
      omega

noncomputable def encoding [Fintype A] :
    RootedEdgeEncoding (coreGraph n A attach) (.inl (Fin.last n)) where
  parent := parent n A attach
  rank := rank n A
  rank_injective := rank_injective n A
  root_rank := by simp [rank]
  parent_root := by simp [parent]
  parent_lt := by
    intro v hv
    cases v with
    | inl i =>
      have hi : i.val<n := by
        have := i.isLt
        by_contra h
        have he : i=Fin.last n := Fin.ext (by simp; omega)
        exact hv (congrArg Sum.inl he)
      simp only [parent,hi,dif_pos,rank]
      omega
    | inr a => simp only [parent,rank]; omega
  adj_iff := by
    intro x y
    cases x with
    | inl i => cases y with
      | inl j =>
        have hi := i.isLt
        have hj := j.isLt
        simp only [coreGraph,parent,Sum.inl.injEq,ne_eq]
        by_cases hi' : i.val<n <;> by_cases hj' : j.val<n <;>
          simp only [hi',hj',dif_pos,dif_neg,Sum.inl.injEq,Fin.ext_iff,Fin.val_last] <;> omega
      | inr a =>
        simp only [coreGraph,parent,Sum.inr_ne_inl,not_false_eq_true,true_and,Sum.inl.injEq]
        split_ifs <;> simp [eq_comm]
    | inr a => cases y with
      | inl j =>
        simp only [coreGraph,parent,Sum.inr_ne_inl,not_false_eq_true,true_and,Sum.inl.injEq]
        split_ifs <;> simp [eq_comm]
      | inr b => simp [coreGraph,parent]

end ExactPath.ValleyPattern.WeightedSpine
