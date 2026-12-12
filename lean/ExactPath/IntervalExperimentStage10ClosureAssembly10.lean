import ExactPath.IntervalExperimentStage10ClosureAssembly10_0000

namespace ExactPath.IntervalExperiment.Kernel.Stage10
open Finite
noncomputable section
set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option Elab.async false

theorem fastClosed10 : shiftClosureCheck catalogue masks 10=true := by
  apply shiftClosure_of_rectangles
  intro size hp hl
  have h : size=1 ∨ size=2 ∨ size=3 ∨ size=4 ∨ size=5 ∨ size=6 ∨ size=7 ∨ size=8 ∨ size=9 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact fastRect10_1_0000000
  · exact fastRect10_2_0000000
  · exact fastRect10_3_0000000
  · exact fastRect10_4_0000000
  · exact fastRect10_5_0000000
  · exact fastRect10_6_0000000
  · exact fastRect10_7_0000000
  · exact fastRect10_8_0000000
  · exact fastRect10_9_0000000

end
end ExactPath.IntervalExperiment.Kernel.Stage10
