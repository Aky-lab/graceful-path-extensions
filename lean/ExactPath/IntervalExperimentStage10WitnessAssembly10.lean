import ExactPath.IntervalExperimentStage10WitnessAssembly10_0000

namespace ExactPath.IntervalExperiment.Kernel.Stage10
open Finite
noncomputable section
set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option Elab.async false

theorem fastWitnesses10 : (families 10).checkAll catalogue 10=true := w10_root_checked
theorem fastOrdered10 : (catalogue 10).check 0 2329675494393550981378=true := w10_root_ordered
theorem fastSize10 : (catalogue 10).size=2911 := w10_root_size

end
end ExactPath.IntervalExperiment.Kernel.Stage10
