import ExactPath.IntervalExperimentKernelRectangles

namespace ExactPath.IntervalExperiment.Kernel

/-- Exact edge-set representation. Its injectivity on the admitted bounded,
nonduplicated sorted tuples is proved in the mathematical bridge. -/
def edgeIndex (e : Edge) : Nat := 16*e.1+e.2

def edgeMask : Order → Nat
  | [] => 0
  | e::es => (2^(edgeIndex e)) ||| edgeMask es

/-- This numerical choice is only a reflection-invariant lookup key. It is not
assumed to coincide with the literal lexicographic normal form. -/
def reflectionKey (m : Nat) (es : Order) : Nat :=
  max (edgeMask es) (edgeMask (reflectEdges m es))

def rawJoin (outer inside : Order) (size : Nat) (cut : Cut) (flipped : Bool) : Order :=
  raised outer size cut.gap ++ [cut.bridge] ++ placeInner inside size cut.gap flipped

/-- The masks of the common outer component are shared by all inner choices. -/
def maskRectangle (C M : Nat → KeyTree) (n size : Nat) (outer inner : KeyTree) : Bool :=
  outer.all fun outerCode =>
    let es := decodeOrder (n-size-1) outerCode
    (cuts es size).all fun cut =>
      let common := raised es size cut.gap ++ [cut.bridge]
      let direct := edgeMask common
      let reflected := edgeMask (reflectEdges (n-1) common)
      inner.all fun innerCode =>
        let fs := decodeOrder (size-1) innerCode
        let left := placeInner fs size cut.gap false
        let right := placeInner fs size cut.gap true
        (M n).contains (max (direct ||| edgeMask left)
          (reflected ||| edgeMask (reflectEdges (n-1) left))) &&
        (M n).contains (max (direct ||| edgeMask right)
          (reflected ||| edgeMask (reflectEdges (n-1) right)))

def packedKeyTree : Nat → Nat → Nat → Nat → KeyTree
  | 0,_,_,_ => .nil
  | depth+1,width,count,packed =>
    if count=0 then .nil else
      let mid := count/2
      .node (packedKeyTree depth width mid packed)
        ((packed >>> (width*mid)) % (2^width))
        (packedKeyTree depth width (count-mid-1) (packed >>> (width*(mid+1))))

end ExactPath.IntervalExperiment.Kernel
