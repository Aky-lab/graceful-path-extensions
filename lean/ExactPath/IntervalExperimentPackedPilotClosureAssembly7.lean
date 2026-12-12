import ExactPath.IntervalExperimentPackedPilotClosureAssembly7_0000

namespace ExactPath.IntervalExperiment.Kernel.IntervalExperimentPackedPilot
noncomputable section
set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option Elab.async false

theorem closed7 : closureCheck catalogue 7=true := by
  apply closure_of_rectangles
  intro size hp hl
  have h : size=1 ∨ size=2 ∨ size=3 ∨ size=4 ∨ size=5 ∨ size=6 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl
  · exact rect7_1_000000
  · exact rect7_2_000007
  · exact rect7_3_000008
  · exact rect7_4_000009
  · exact rect7_5_000010
  · exact rect7_6_000011

end
end ExactPath.IntervalExperiment.Kernel.IntervalExperimentPackedPilot
