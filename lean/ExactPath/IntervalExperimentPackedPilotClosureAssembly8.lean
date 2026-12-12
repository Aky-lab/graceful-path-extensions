import ExactPath.IntervalExperimentPackedPilotClosureAssembly8_0000

namespace ExactPath.IntervalExperiment.Kernel.IntervalExperimentPackedPilot
noncomputable section
set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option Elab.async false

theorem closed8 : closureCheck catalogue 8=true := by
  apply closure_of_rectangles
  intro size hp hl
  have h : size=1 ∨ size=2 ∨ size=3 ∨ size=4 ∨ size=5 ∨ size=6 ∨ size=7 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact rect8_1_000000
  · exact rect8_2_000025
  · exact rect8_3_000026
  · exact rect8_4_000027
  · exact rect8_5_000028
  · exact rect8_6_000029
  · exact rect8_7_000030

end
end ExactPath.IntervalExperiment.Kernel.IntervalExperimentPackedPilot
