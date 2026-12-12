import ExactPath.IntervalExperimentKernel

namespace ExactPath.IntervalExperiment.Kernel

def closureRect (C : Nat → KeyTree) (n size : Nat) (outer inner : KeyTree) : Bool :=
  outer.all fun outerCode =>
    let es := decodeOrder (n-size-1) outerCode
    (cuts es size).all fun cut =>
      inner.all fun innerCode =>
        let fs := decodeOrder (size-1) innerCode
        (C n).contains (orderCode (join es fs size cut false)) &&
        (C n).contains (orderCode (join es fs size cut true))

def KeyTree.subtree : List Bool → KeyTree → KeyTree
  | [], t => t
  | _::_, .nil => .nil
  | false::path, .node l _ _ => l.subtree path
  | true::path, .node _ _ r => r.subtree path

end ExactPath.IntervalExperiment.Kernel
