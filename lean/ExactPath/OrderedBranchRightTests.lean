import ExactPath.OrderedBranchRightTheorem

namespace ExactPath.OrderedBranchRightTests
open OrderedBranchPacketData

abbrev source : OrderedBranchPacketData where
  E := Fin 2
  length := ![1,2]
  positive := by intro e; fin_cases e <;> decide
  parent := fun _=>none
  parent_ne := by simp

 theorem separate_branch_slack : source.rightSlack 0 (some 1)=1 := by
  rw [source.rightSlack_parent 0 1 (by decide)]
  simp [rightSlack,TipAncestor]

 theorem equality_admitted : source.RightSideTests 0 (fun _=>1) [0] [1] := by
  change (_ ∨ _) ∧ _ ∧ True
  refine ⟨Or.inl rfl,?_,trivial⟩
  rw [separate_branch_slack]
  unfold nonancestorLoad
  have h : ¬source.TipAncestor 0 (some 1) := by
    have h := tipAncestor_parent (F:=source) (show (0:Fin 2)≠1 by decide)
    simp only [source,TipAncestor] at h
    exact h.mp
  simp [h]

 theorem equality_not_strict : ¬source.SideTests (fun _=>1) [0] [1] := by
  intro h
  have hh := h.2.1
  unfold nonancestorLoad at hh
  have hn : ¬source.TipAncestor 0 (some 1) := by
    have h := tipAncestor_parent (F:=source) (show (0:Fin 2)≠1 by decide)
    simp only [source,TipAncestor] at h
    exact h.mp
  simp [hn] at hh

end ExactPath.OrderedBranchRightTests
