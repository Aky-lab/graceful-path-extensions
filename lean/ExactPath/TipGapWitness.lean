import ExactPath.TipGapInsertion

namespace ExactPath.TipGap

noncomputable def twoEdgeEquiv : Fin 11 ≃ twoGraph.edgeSet :=
  Equiv.ofBijective (fun i => ⟨twoEdge i, twoEdge_mem i⟩) ⟨
    fun _ _ h => twoEdge_injective (congrArg Subtype.val h), by
    rintro ⟨e, he⟩
    rw [twoGraph, SimpleGraph.edgeSet_fromEdgeSet] at he
    obtain ⟨i, hi⟩ := he.1
    exact ⟨i, Subtype.ext hi⟩⟩

def oldWitnessRank : Fin 10 → Fin 10 := ![0,6,2,4,3,1,5,7,8,9]
def oldWitnessColor : Fin 9 → Fin 9 := ![5,3,1,0,2,4,6,7,8]
def finalWitnessRank : Fin 12 → Fin 12 := ![0,8,2,5,3,1,7,9,10,11,6,4]
def finalWitnessColor : Fin 11 → Fin 11 := ![7,5,2,0,3,6,8,9,10,4,1]

noncomputable def oldWitness : GracefulLabeling tenGraph 9 where
  label := Equiv.ofBijective oldWitnessRank (by decide)
  colors := tenEdgeEquiv.symm.trans (Equiv.ofBijective oldWitnessColor (by decide))
  edge_length e := by
    obtain ⟨i,rfl⟩ := tenEdgeEquiv.surjective e
    change edgeLength (fun v => (oldWitnessRank v).val) (tenEdge i) =
      (oldWitnessColor (tenEdgeEquiv.symm (tenEdgeEquiv i))).val + 1
    rw [Equiv.symm_apply_apply]
    fin_cases i <;> decide

noncomputable def finalWitness : GracefulLabeling twoGraph 11 where
  label := Equiv.ofBijective finalWitnessRank (by decide)
  colors := twoEdgeEquiv.symm.trans (Equiv.ofBijective finalWitnessColor (by decide))
  edge_length e := by
    obtain ⟨i,rfl⟩ := twoEdgeEquiv.surjective e
    change edgeLength (fun v => (finalWitnessRank v).val) (twoEdge i) =
      (finalWitnessColor (twoEdgeEquiv.symm (twoEdgeEquiv i))).val + 1
    rw [Equiv.symm_apply_apply]
    fin_cases i <;> decide

/-- The separated insertion is literal: x has final rank 6 and y rank 4.
All ten old named vertices retain their relative order. -/
theorem separated_witness_layout (v : Fin 12) :
    (finalWitness.label v).val =
      finalRank oldWitness.label (openTwo 6 4) 6 4 v := by
  fin_cases v <;> decide

theorem separated_witness :
    ∃ f : GracefulLabeling tenGraph 9, ∃ F : GracefulLabeling twoGraph 11,
      ∀ v, (F.label v).val = finalRank f.label (openTwo 6 4) 6 4 v :=
  ⟨oldWitness, finalWitness, separated_witness_layout⟩

end ExactPath.TipGap
