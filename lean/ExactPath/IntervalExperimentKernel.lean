import Std
import Lean.Elab.Tactic.Decide

/-! A small computation-only kernel checker. Its definitions are connected to
the graph-level literal specification in `IntervalExperimentKernelBridge`.
No execution result is used as a proof; certificate equations reduce in Lean's
kernel, and the checker has no external implementation or additional axiom. -/
namespace ExactPath.IntervalExperiment.Kernel

abbrev Edge := Nat × Nat
abbrev Order := List Edge
local instance : Ord Edge := lexOrd

def lexLE {α : Type} [Ord α] (a b : α) : Bool := compare a b != .gt

def insertBy {α : Type} (le : α → α → Bool) (a : α) : List α → List α
  | [] => [a]
  | b::bs => if le a b then a::b::bs else b::insertBy le a bs

def sortBy {α : Type} (le : α → α → Bool) : List α → List α
  | [] => []
  | a::as => insertBy le a (sortBy le as)

def orientEdge (e : Edge) : Edge := (min e.1 e.2,max e.1 e.2)
def reflectEdges (m : Nat) (es : Order) : Order := es.map (fun e => (m-e.2,m-e.1))
def normalize (es : Order) : Order :=
  let direct := sortBy lexLE (es.map orientEdge)
  let reflected := sortBy lexLE (reflectEdges es.length direct)
  if lexLE direct reflected then direct else reflected

def crosses (e : Edge) (gap : Nat) : Bool := decide (e.1<gap ∧ gap≤e.2)
def flatLengths (outer : Order) (gap : Nat) : List Nat :=
  sortBy (fun a b => decide (a≤b)) ((outer.filter (fun e => !crosses e gap)).map (fun e => e.2-e.1))
def cutGood (outer : Order) (size gap : Nat) : Bool :=
  let flat := flatLengths outer gap
  flat == (List.range flat.length).map (fun i => (i+1)*size)
def raiseRank (size gap rank : Nat) : Nat := rank+if gap≤rank then size else 0
def raised (outer : Order) (size gap : Nat) : Order :=
  outer.map (fun e => (raiseRank size gap e.1,raiseRank size gap e.2))

structure Cut where
  gap : Nat
  bridge : Edge
  deriving DecidableEq

def bridgeCandidates (outer : Order) (size gap j : Nat) : List Edge :=
  let rank := gap+j
  let distance := ((flatLengths outer gap).length+1)*size
  ([((rank : Int)-(distance : Int)),((rank : Int)+(distance : Int))].filter fun q =>
    decide (0≤q ∧ q<((outer.length+1+size : Nat) : Int) ∧
      ¬ ((gap : Int)≤q ∧ q<((gap+size : Nat) : Int)))).map fun q => orientEdge (rank,q.toNat)
def cuts (outer : Order) (size : Nat) : List Cut :=
  (List.range (outer.length+2)).flatMap fun gap =>
    if cutGood outer size gap then
      (List.range size).flatMap fun j => (bridgeCandidates outer size gap j).map (fun e => ⟨gap,e⟩)
    else []
def placeInner (inside : Order) (size gap : Nat) (flipped : Bool) : Order :=
  if flipped then inside.map (fun e => (gap+size-1-e.2,gap+size-1-e.1))
  else inside.map (fun e => (gap+e.1,gap+e.2))
def join (outer inside : Order) (size : Nat) (cut : Cut) (flipped : Bool) : Order :=
  normalize (raised outer size cut.gap ++ [cut.bridge] ++ placeInner inside size cut.gap flipped)

def orderCode : Order → Nat
  | [] => 0
  | e::es => 1+16*e.1+e.2+257*orderCode es
def decodeOrder : Nat → Nat → Order
  | 0,_ => []
  | n+1,code =>
    let digit := code%257-1
    (digit/16,digit%16)::decodeOrder n (code/257)

inductive KeyTree where
  | nil
  | node (left : KeyTree) (key : Nat) (right : KeyTree)
  deriving Inhabited

def KeyTree.size : KeyTree → Nat
  | .nil => 0
  | .node l _ r => l.size+r.size+1
def KeyTree.contains (key : Nat) : KeyTree → Bool
  | .nil => false
  | .node l k r => if key<k then l.contains key else if k<key then r.contains key else true
def KeyTree.all (p : Nat → Bool) : KeyTree → Bool
  | .nil => true
  | .node l k r => l.all p && p k && r.all p
def KeyTree.check : KeyTree → Nat → Nat → Bool
  | .nil,_,_ => true
  | .node l k r,lo,hi => decide (lo≤k ∧ k<hi) && l.check lo k && r.check (k+1) hi

structure JoinWitness where
  size : Nat
  outerCode : Nat
  innerCode : Nat
  cut : Cut
  flipped : Bool

def witnessOrder (n : Nat) (w : JoinWitness) : Order :=
  join (decodeOrder (n-w.size-1) w.outerCode) (decodeOrder (w.size-1) w.innerCode) w.size w.cut w.flipped

def witnessCheck (C : Nat → KeyTree) (n key : Nat) (w : JoinWitness) : Bool :=
  decide (0<w.size ∧ w.size<n) &&
  (C (n-w.size)).contains w.outerCode && (C w.size).contains w.innerCode &&
  (cuts (decodeOrder (n-w.size-1) w.outerCode) w.size).any (fun c => decide (c=w.cut)) &&
  (orderCode (witnessOrder n w) == key)

inductive WitnessTree where
  | nil
  | node (left : WitnessTree) (key : Nat) (witness : JoinWitness) (right : WitnessTree)

def WitnessTree.forget : WitnessTree → KeyTree
  | .nil => .nil
  | .node l key _ r => .node l.forget key r.forget

def WitnessTree.checkAll (C : Nat → KeyTree) (n : Nat) : WitnessTree → Bool
  | .nil => true
  | .node l key w r => l.checkAll C n && witnessCheck C n key w && r.checkAll C n

def closureAt (C : Nat → KeyTree) (n size outerCode : Nat) : Bool :=
  let outer := decodeOrder (n-size-1) outerCode
  (cuts outer size).all fun cut =>
    (C size).all fun innerCode =>
      let inside := decodeOrder (size-1) innerCode
      (C n).contains (orderCode (join outer inside size cut false)) &&
      (C n).contains (orderCode (join outer inside size cut true))
def closureCheck (C : Nat → KeyTree) (n : Nat) : Bool :=
  ((List.range n).drop 1).all fun size => (C (n-size)).all (closureAt C n size)

end ExactPath.IntervalExperiment.Kernel
