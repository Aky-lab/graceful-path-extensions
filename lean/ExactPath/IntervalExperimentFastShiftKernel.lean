import ExactPath.IntervalExperimentFastKernel
import ExactPath.IntervalExperimentBitsetTransforms

namespace ExactPath.IntervalExperiment.Kernel

def shiftClosureCheck (C M : Nat → KeyTree) (n : Nat) : Bool :=
  ((List.range n).drop 1).all fun size => shiftRectangle M n size (C (n-size)) (C size)

end ExactPath.IntervalExperiment.Kernel
