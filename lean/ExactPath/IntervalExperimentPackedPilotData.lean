import ExactPath.IntervalExperimentPackedPilotData2
import ExactPath.IntervalExperimentPackedPilotData3
import ExactPath.IntervalExperimentPackedPilotData4
import ExactPath.IntervalExperimentPackedPilotData5
import ExactPath.IntervalExperimentPackedPilotData6
import ExactPath.IntervalExperimentPackedPilotData7
import ExactPath.IntervalExperimentPackedPilotData8
import ExactPath.IntervalExperimentPackedPilotData9

namespace ExactPath.IntervalExperiment.Kernel.IntervalExperimentPackedPilot
noncomputable section
set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option Elab.async false

def families : Nat → WitnessTree
 | 2 => family2
 | 3 => family3
 | 4 => family4
 | 5 => family5
 | 6 => family6
 | 7 => family7
 | 8 => family8
 | 9 => family9
 | _ => .nil
def catalogue : Nat → KeyTree
 | 0 => .nil
 | 1 => .node .nil 0 .nil
 | n => (families n).forget

end
end ExactPath.IntervalExperiment.Kernel.IntervalExperimentPackedPilot
