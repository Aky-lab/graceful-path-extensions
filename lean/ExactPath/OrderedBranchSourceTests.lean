import ExactPath.OrderedBranchSourceTheorem

namespace ExactPath
open OrderedBranchPacketData

private abbrev threeBranchSource : OrderedBranchPacketData where
  E := Fin 3
  length := ![1,4,2]
  positive := by intro e; fin_cases e <;> decide
  parent := fun _ => none
  parent_ne := by intro; simp

private abbrev threeBranchWidth : Fin 3 → ℕ := ![1,2,1]

/-- Independent source names: three distinct root branches with edge lengths
1, 4 and 2. The second and third branches lie on opposite sides. -/
example : ∃ f : AlphaLabeling threeBranchSource.graph 7, f.cut=4 := by
  have hw : ∀e, 0<threeBranchWidth e := by intro e; fin_cases e <;> decide
  have hr : threeBranchSource.SideTests threeBranchWidth [0] [1] := by
    refine ⟨Or.inl rfl,?_,trivial⟩
    rw [nonancestorLoad_parent (F := threeBranchSource) threeBranchWidth [0] 1 (by decide)]
    simp [nonancestorLoad,TipAncestor,threeBranchSource,threeBranchWidth]
  have hl : threeBranchSource.SideTests threeBranchWidth [] [2] := by
    refine ⟨Or.inl rfl,?_,trivial⟩
    simp [threeBranchWidth,nonancestorLoad]
  have h := source_balanced_alpha threeBranchSource threeBranchWidth hw 0 rfl rfl
    (by intro e he; fin_cases e <;> simp_all [threeBranchSource,threeBranchWidth])
    [1] [2] (by decide) (by intro e; fin_cases e <;> simp) hr hl
  simpa [threeBranchWidth] using h

#print axioms OrderedBranchPacketData.sourceSide
#print axioms OrderedBranchPacketData.source_balanced_alpha
#print axioms orderedBranchActualSource_balanced_alpha
#print axioms orderedBranchOriginalEmbedding
#print axioms OrderedBranchPacketData.edgePath_injective

end ExactPath
