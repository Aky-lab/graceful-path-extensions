import ExactPath.IntervalExperimentStage10IndexAssembly10_0000

namespace ExactPath.IntervalExperiment.Kernel.Stage10
open Finite
noncomputable section
set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option Elab.async false

theorem fastIndex10 : (indices 10).checkAll catalogue 10=true := m10_root_checked

end
end ExactPath.IntervalExperiment.Kernel.Stage10
