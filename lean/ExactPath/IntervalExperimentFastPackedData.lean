import ExactPath.IntervalExperimentFastKernel
import ExactPath.IntervalExperimentPackedData

namespace ExactPath.IntervalExperiment.Kernel

/-- Exact candidate serialization only:465 bits per row, including a checked
112-bit cached reflected rank tuple. No decoding correctness is assumed by the
mathematical endpoint; all resulting rows must pass their semantic checks. -/
def packedFastWitnessTree : Nat → Nat → Nat → FastWitnessTree
  | 0,_,_ => .nil
  | depth+1,count,packed =>
    if count=0 then .nil else
      let mid := count/2
      let row := (packed >>> (465*mid)) % (2^465)
      .node (packedFastWitnessTree depth mid packed) (row % (2^112))
        ⟨(row >>> 353) % (2^112),unpackWitness row⟩
        (packedFastWitnessTree depth (count-mid-1) (packed >>> (465*(mid+1))))

/-- Exact candidate mask/code index rows,256+112 bits each. -/
def packedMaskIndex : Nat → Nat → Nat → MaskIndex
  | 0,_,_ => .nil
  | depth+1,count,packed =>
    if count=0 then .nil else
      let mid := count/2
      let row := (packed >>> (368*mid)) % (2^368)
      .node (packedMaskIndex depth mid packed) (row % (2^256)) ((row >>> 256) % (2^112))
        (packedMaskIndex depth (count-mid-1) (packed >>> (368*(mid+1))))

end ExactPath.IntervalExperiment.Kernel
