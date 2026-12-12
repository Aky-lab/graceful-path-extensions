import ExactPath.IntervalExperimentPackedPilotClosureAssembly9_0000

namespace ExactPath.IntervalExperiment.Kernel.IntervalExperimentPackedPilot
noncomputable section
set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option Elab.async false

theorem closed9 : closureCheck catalogue 9=true := by
  apply closure_of_rectangles
  intro size hp hl
  have h : size=1 ∨ size=2 ∨ size=3 ∨ size=4 ∨ size=5 ∨ size=6 ∨ size=7 ∨ size=8 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact rect9_1_000000
  · exact rect9_2_000097
  · exact rect9_3_000104
  · exact rect9_4_000105
  · exact rect9_5_000106
  · exact rect9_6_000107
  · exact rect9_7_000108
  · exact rect9_8_000112

end
end ExactPath.IntervalExperiment.Kernel.IntervalExperimentPackedPilot
