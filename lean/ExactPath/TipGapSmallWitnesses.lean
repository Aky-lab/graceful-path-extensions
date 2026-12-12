import ExactPath.TipGapSmallExamples

namespace ExactPath.TipGap.Finite
set_option maxHeartbeats 0

def sixWitnessRanks : Fin 6 → Fin 6 := ![0,3,4,5,1,2]
def nineWitnessRanks : Fin 9 → Fin 9 := ![0,8,3,5,7,4,2,6,1]

/-- The literal six-vertex positive joint-insertion example from the source.
The final new ranks are 3 and 2, so this example uses adjacent slots. -/
theorem six_joint_witness :
    ∃ f : GracefulLabeling (codeGraph sixCode) 5, (f.label : Fin 6 → Fin 6)=sixWitnessRanks ∧
      ∃ H : GracefulLabeling (codeGraph (finalCode sixCode 1)) 7,
        (∀ v, (H.label v).val=jointNat f.label 3 2 v) ∧
        List.ofFn (fun v => (H.label v).val)=[0,5,6,7,1,4,3,2] := by
  let e : Fin 6 ≃ Fin 6 := Equiv.ofBijective sixWitnessRanks (by decide +kernel)
  obtain ⟨f,hf⟩ := (codeLengths_iff_graceful sixCode_good e).mp (by decide +kernel)
  obtain ⟨H,hH⟩ := (joint_iff_graceful sixCode_good 1 e 3 2 (by decide)).mp (by decide +kernel)
  refine ⟨f,by rw [hf]; rfl,H,?_,?_⟩
  · rw [hf]; exact hH
  · simp only [hH]
    decide +kernel

/-- The source's named nine-vertex order succeeds with separated final slots
8 and 4, retaining the relative order of every old vertex. -/
theorem nine_separated_witness :
    ∃ f : GracefulLabeling (codeGraph nineCode) 8, (f.label : Fin 9 → Fin 9)=nineWitnessRanks ∧
      ∃ H : GracefulLabeling (codeGraph (finalCode nineCode 8)) 10,
        ∀ v, (H.label v).val=jointNat f.label 8 4 v := by
  let e : Fin 9 ≃ Fin 9 := Equiv.ofBijective nineWitnessRanks (by decide +kernel)
  obtain ⟨f,hf⟩ := (codeLengths_iff_graceful nineCode_good e).mp (by decide +kernel)
  obtain ⟨H,hH⟩ := (joint_iff_graceful nineCode_good 8 e 8 4 (by decide)).mp (by decide +kernel)
  refine ⟨f,by rw [hf]; rfl,H,?_⟩
  rw [hf]
  exact hH

end ExactPath.TipGap.Finite
