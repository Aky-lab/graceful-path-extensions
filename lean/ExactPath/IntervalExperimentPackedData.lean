import ExactPath.IntervalExperimentKernel

namespace ExactPath.IntervalExperiment.Kernel

/-- Compact, untrusted storage of one certificate row. The resulting row must
still pass the ordinary join checker; no correctness of packing is assumed. -/
def unpackWitness (row : Nat) : JoinWitness :=
  let outer := (row >>> 112) % (2^112)
  let inner := (row >>> 224) % (2^112)
  let tail := row >>> 336
  ⟨tail % 16,outer,inner,⟨(tail >>> 4) % 16,((tail >>> 8) % 16,(tail >>> 12) % 16)⟩,
    (tail >>> 16) % 2 == 1⟩

/-- Structural recursion on a small depth bound, not a well-founded evaluator.
Each row uses353 bits: three112-bit exact integers, four4-bit ranks/sizes and
one orientation bit. Insufficient depth or an incorrect packed constant simply
fails the separately checked witness, ordering, coverage or size certificates. -/
def packedWitnessTree : Nat → Nat → Nat → WitnessTree
  | 0,_,_ => .nil
  | depth+1,count,packed =>
    if count=0 then .nil else
      let mid := count/2
      let row := (packed >>> (353*mid)) % (2^353)
      .node (packedWitnessTree depth mid packed) (row % (2^112)) (unpackWitness row)
        (packedWitnessTree depth (count-mid-1) (packed >>> (353*(mid+1))))

end ExactPath.IntervalExperiment.Kernel
