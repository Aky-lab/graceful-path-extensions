import ExactPath.FiniteReportDepthData

/-! Pure descending-length search on named vertices. Assignments retain vertex
identities: no graph-isomorphism quotient or rank-edge deduplication is used. -/
namespace ExactPath.NestedDepth
open FiniteReport
abbrev Assignment := List (Nat × Nat)

/-- Extend a consistent partial injection: an established vertex must keep its
rank, and a fresh vertex must receive an unused rank. -/
def fits (s : Assignment) (u a : Nat) : Bool :=
  match s.find? (fun p => p.1==u) with
  | some p => p.2==a
  | none => !(s.any fun p => p.2==a)

def addPair (s : Assignment) (u a v b : Nat) : Option Assignment :=
  if fits s u a && fits ((u,a)::s) v b then some ((v,b)::(u,a)::s) else none

structure SearchState where
  remaining : List (Nat × Nat)
  assignment : Assignment
  deriving DecidableEq

/-- Try every remaining named edge, both orientations, and every placement of
its lower endpoint. The next length is fixed; no labeling is relabeled. -/
def next (n d : Nat) (s : SearchState) : List SearchState :=
  s.remaining.flatMap fun e => [e,(e.2,e.1)].flatMap fun p =>
    (List.range (n-d)).flatMap fun a =>
      match addPair s.assignment p.1 a p.2 (a+d) with
      | none => []
      | some t => [⟨s.remaining.erase e,t⟩]

def choices (n u : Nat) (s : Assignment) : List Nat :=
  match s.find? (fun p => p.1==u) with
  | some p => [p.2]
  | none => List.range n

/-- Finish all named positions, also handling isolated vertices. The literal
12-vertex source has no isolated vertices, so every choice is already forced. -/
def finish (n : Nat) : Nat → Nat → Assignment → List (List Nat)
  | 0,_,_ => [[]]
  | k+1,u,s => (choices n u s).flatMap fun a =>
      if fits s u a then (finish n k (u+1) ((u,a)::s)).map (a::·) else []

def search (n : Nat) : Nat → SearchState → List (List Nat)
  | 0,s => finish n n 0 s.assignment
  | d+1,s => (next n (d+1) s).flatMap (search n d)

/-- A direct independent test on named vectors, deliberately not on graph
isomorphism classes or on the search trace. -/
def namedGood (n : Nat) (es : List (Nat × Nat)) (r : List Nat) : Bool :=
  decide (sort (·≤·) r=List.range n) &&
  decide (sort (·≤·) (es.map fun e => distance (r.getD e.1 n) (r.getD e.2 n))=
    List.range' 1 (n-1))

def namedOrders (n : Nat) (es : List (Nat × Nat)) : List (List Nat) :=
  (search n (n-1) ⟨es,[]⟩).filter (namedGood n es)

def rankEdges (es : List (Nat × Nat)) (r : List Nat) : DepthOrder :=
  es.map fun e => let a:=r.getD e.1 0; let b:=r.getD e.2 0; (min a b,max a b)

/-- Canonical edge ordering changes no vertex rank. It is only a cache key;
named vectors remain separate occurrences in every histogram. -/
def canonicalRankEdges (es : List (Nat × Nat)) (r : List Nat) : DepthOrder :=
  sort (fun x y => x.1<y.1 || (x.1=y.1 && x.2≤y.2)) (rankEdges es r)

def nestedDepth (r : List Nat) : Nat :=
  deletionDepth (canonicalRankEdges nestedWitnessTree r)

def nestedOrders := namedOrders 12 nestedWitnessTree

end ExactPath.NestedDepth
