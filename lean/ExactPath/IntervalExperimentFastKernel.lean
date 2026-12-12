import ExactPath.IntervalExperimentBitsetKernel

namespace ExactPath.IntervalExperiment.Kernel
local instance fastKernelOrd : Ord Edge := lexOrd

/-- A linear adjacent-key check; transitivity is proved in the bridge. -/
def strictEdges : Order → Bool
  | [] => true
  | [_] => true
  | a::b::es => decide (edgeIndex a<edgeIndex b) && strictEdges (b::es)

/-- The supplied reflected tuple is untrusted. Exact edge-set equality and
strict ordering certify it before the lexicographic normal-form test is used. -/
def canonicalCheck (n code reflectedCode : Nat) : Bool :=
  let es := decodeOrder (n-1) code
  let fs := decodeOrder (n-1) reflectedCode
  decide (0<n) && es.all (fun e=>decide (e.1<e.2 ∧ e.2<n)) && strictEdges es &&
    fs.all (fun e=>decide (e.1<e.2 ∧ e.2<n)) && strictEdges fs &&
    (edgeMask fs == edgeMask (reflectEdges (n-1) es)) && lexLE es fs &&
    (orderCode es == code)

/-- Validate the chosen gap directly instead of enumerating every other gap.
The allowed bridge endpoints are still exactly the literal procedure's ones. -/
def localCutCheck (outer : Order) (size : Nat) (cut : Cut) : Bool :=
  decide (cut.gap<outer.length+2) && cutGood outer size cut.gap &&
    (List.range size).any (fun j => (bridgeCandidates outer size cut.gap j).any
      (fun e=>decide (e=cut.bridge)))

structure CachedJoinWitness where
  reflectedCode : Nat
  joinWitness : JoinWitness

def fastWitnessCheck (C : Nat → KeyTree) (n code : Nat) (cached : CachedJoinWitness) : Bool :=
  let w := cached.joinWitness
  let es := decodeOrder (n-w.size-1) w.outerCode
  let fs := decodeOrder (w.size-1) w.innerCode
  canonicalCheck n code cached.reflectedCode && decide (0<w.size ∧ w.size<n) &&
    (C (n-w.size)).contains w.outerCode && (C w.size).contains w.innerCode &&
    localCutCheck es w.size w.cut &&
    (reflectionKey (n-1) (decodeOrder (n-1) code) ==
      reflectionKey (n-1) (rawJoin es fs w.size w.cut w.flipped))

inductive FastWitnessTree where
  | nil
  | node (left : FastWitnessTree) (code : Nat) (witness : CachedJoinWitness) (right : FastWitnessTree)

def FastWitnessTree.forget : FastWitnessTree → KeyTree
  | .nil => .nil
  | .node l code _ r => .node l.forget code r.forget

def FastWitnessTree.checkAll (C : Nat → KeyTree) (n : Nat) : FastWitnessTree → Bool
  | .nil => true
  | .node l code w r => l.checkAll C n && fastWitnessCheck C n code w && r.checkAll C n

/-- A checked secondary index from reflection keys to literal rank-code states. -/
inductive MaskIndex where
  | nil
  | node (left : MaskIndex) (mask code : Nat) (right : MaskIndex)

def MaskIndex.forget : MaskIndex → KeyTree
  | .nil => .nil
  | .node l key _ r => .node l.forget key r.forget

def MaskIndex.checkAll (C : Nat → KeyTree) (n : Nat) : MaskIndex → Bool
  | .nil => true
  | .node l key code r => l.checkAll C n &&
      ((C n).contains code && (reflectionKey (n-1) (decodeOrder (n-1) code)==key)) &&
      r.checkAll C n

/-- Exhaustive size loop. Rectangular shards are assembled with explicit
left/root/right coverage, just as in the literal checker rehearsal. -/
def fastClosureCheck (C M : Nat → KeyTree) (n : Nat) : Bool :=
  ((List.range n).drop 1).all fun size => maskRectangle C M n size (C (n-size)) (C size)

end ExactPath.IntervalExperiment.Kernel
