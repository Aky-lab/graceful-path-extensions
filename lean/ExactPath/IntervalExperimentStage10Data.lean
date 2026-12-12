import ExactPath.IntervalExperimentFastDataWitness10
import ExactPath.IntervalExperimentFastDataIndex10
import ExactPath.IntervalExperimentPackedPilotData

/-! A pure cumulative provider through order ten. Later stages may extend this
provider without changing it or importing their data into this checkpoint. -/
namespace ExactPath.IntervalExperiment.Kernel.Stage10
open Finite
noncomputable section

def families : Nat → FastWitnessTree
  | 10 => family10
  | _ => .nil

def indices : Nat → MaskIndex
  | 10 => index10
  | _ => .nil

def catalogue (n : Nat) : KeyTree :=
  if n≤9 then IntervalExperimentPackedPilot.catalogue n else (families n).forget

def masks (n : Nat) : KeyTree := (indices n).forget

end
end ExactPath.IntervalExperiment.Kernel.Stage10
