import Mathlib.Data.List.Sort
import Mathlib.Data.Prod.Lex
import Std.Data.TreeSet.Lemmas
import Mathlib.Tactic

/-! Literal recursive interval-join enumeration.  Edge endpoints, sorted tuples,
reflection, gap tests and both inner orientations are retained explicitly. -/
namespace ExactPath.IntervalExperiment

abbrev Edge := ℕ ×ₗ ℕ
abbrev Order := List Edge
abbrev Orders := Std.TreeSet Order

/-- The same lexicographic comparison used for Python pairs and tuples. -/
def lexLE {α : Type} [Ord α] (a b : α) : Bool := compare a b != .gt

def sortEdges (es : Order) : Order := es.insertionSort (fun a b => lexLE a b = true)

def orientEdge (e : Edge) : Edge := (min e.1 e.2, max e.1 e.2)

def reflectEdges (m : ℕ) (es : Order) : Order :=
  es.map (fun e => (m-e.2,m-e.1))

/-- Literal `normalize` in `verify_interval_tree_joins.py`: order each edge,
sort the edge tuples, and take the smaller tuple after simultaneous reflection. -/
def normalize (es : Order) : Order :=
  let direct := sortEdges (es.map orientEdge)
  let reflected := sortEdges (reflectEdges es.length direct)
  if lexLE direct reflected then direct else reflected

/-- An outer edge crosses a gap exactly when its lower endpoint is below the
gap and its upper endpoint is at or above it. -/
def crosses (e : Edge) (gap : ℕ) : Bool := decide (e.1 < gap ∧ gap ≤ e.2)

def flatLengths (outer : Order) (gap : ℕ) : List ℕ :=
  ((outer.filter (fun e => !crosses e gap)).map (fun e => e.2-e.1)).insertionSort (· ≤ ·)

def cutGood (outer : Order) (size gap : ℕ) : Bool :=
  let flat := flatLengths outer gap
  flat == (List.range flat.length).map (fun i => (i+1)*size)

def raiseRank (size gap rank : ℕ) : ℕ := rank + if gap ≤ rank then size else 0

def raised (outer : Order) (size gap : ℕ) : Order :=
  outer.map (fun e => (raiseRank size gap e.1, raiseRank size gap e.2))

structure Cut where
  gap : ℕ
  bridge : Edge
  deriving DecidableEq, BEq

/-- Signed candidates are essential: a negative proposed outer rank must be
rejected, not truncated to zero. -/
def bridgeCandidates (outer : Order) (size gap j : ℕ) : List Edge :=
  let rank := gap+j
  let distance := ((flatLengths outer gap).length+1)*size
  ([((rank : ℤ)-(distance : ℤ)),((rank : ℤ)+(distance : ℤ))].filter fun q =>
    decide (0 ≤ q ∧ q < ((outer.length+1+size : ℕ) : ℤ) ∧
      ¬ ((gap : ℤ) ≤ q ∧ q < ((gap+size : ℕ) : ℤ)))).map fun q =>
        orientEdge (rank,q.toNat)

def cuts (outer : Order) (size : ℕ) : List Cut :=
  (List.range (outer.length+2)).flatMap fun gap =>
    if cutGood outer size gap then
      (List.range size).flatMap fun j =>
        (bridgeCandidates outer size gap j).map (fun e => ⟨gap,e⟩)
    else []

/-- The two literal placements of the inner interval. -/
def placeInner (inside : Order) (size gap : ℕ) (flipped : Bool) : Order :=
  if flipped then inside.map (fun e => (gap+size-1-e.2,gap+size-1-e.1))
  else inside.map (fun e => (gap+e.1,gap+e.2))

def join (outer inside : Order) (size : ℕ) (cut : Cut) (flipped : Bool) : Order :=
  normalize (raised outer size cut.gap ++ [cut.bridge] ++
    placeInner inside size cut.gap flipped)

/-- All literal outputs before finite-set deduplication. -/
def outputs (states : ℕ → List Order) (n : ℕ) : List Order :=
  ((List.range n).drop 1).flatMap fun size =>
    (states (n-size)).flatMap fun outer =>
      (cuts outer size).flatMap fun cut =>
        (states size).flatMap fun inside =>
          [join outer inside size cut false, join outer inside size cut true]

def grow (states : ℕ → List Order) (n : ℕ) : Orders :=
  Std.TreeSet.ofList (outputs states n)

/-- A concrete execution history. Index zero is empty and index one is the
singleton; subsequent entries perform exactly one recursive join stage. -/
def levels : ℕ → List (List Order)
  | 0 => [[]]
  | n+1 =>
    let previous := levels n
    previous ++ [if n=0 then [[]] else (grow (fun k => previous[k]?.getD []) (n+1)).toList]

def orders (n : ℕ) : List Order := (levels n)[n]?.getD []

end ExactPath.IntervalExperiment
