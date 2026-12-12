import ExactPath.FiniteReportGraphData

namespace ExactPath.FiniteReport

abbrev DepthOrder := List (Nat × Nat)

def eraseVertex (es : DepthOrder) (h : Nat) : DepthOrder :=
  (es.filter (fun e => e.1!=h && e.2!=h)).map fun e =>
    (e.1-(if h<e.1 then 1 else 0),e.2-(if h<e.2 then 1 else 0))

def deletable (es : DepthOrder) (h : Nat) : Bool :=
  decide ((es.filter (fun e => e.1=h || e.2=h)).length=1) &&
  (sort (·≤·) ((eraseVertex es h).map fun e => e.2-e.1)==List.range' 1 (es.length-1))

def deletionChildren (es : DepthOrder) : List DepthOrder :=
  ((List.range (es.length+1)).filter (deletable es)).map (eraseVertex es)

/-- Structural fuel makes the finite depth computation a kernel computation. -/
def deletionDepthFuel : Nat → DepthOrder → Nat
  | 0,_ => 0
  | k+1,es => ((deletionChildren es).map (fun child => 1+deletionDepthFuel k child)).foldl max 0

def deletionDepth (es : DepthOrder) := deletionDepthFuel es.length es

def nestedWitnessRanks : List Nat := [2,7,5,3,6,4,8,1,9,0,11,10]
def nestedWitnessTree : DepthOrder :=
  [(0,1),(1,2),(1,3),(3,4),(2,5),(0,6),(6,7),(7,8),(8,9),(9,10),(9,11)]
def nestedWitnessEdges : DepthOrder := nestedWitnessTree.map fun e =>
  let a := nestedWitnessRanks.getD e.1 0
  let b := nestedWitnessRanks.getD e.2 0
  (min a b,max a b)

def nestedWitnessFixture : GraphFixture :=
  ⟨sort (fun a b => distance a.1 a.2≤distance b.1 b.2) nestedWitnessEdges⟩

theorem nestedWitness_valid : nestedWitnessFixture.valid=true := by decide +kernel
theorem nestedWitness_covered : nestedWitnessFixture.covered=true := by decide +kernel
theorem nestedWitness_depth_seven : deletionDepth nestedWitnessEdges=7 := by decide +kernel

def nestedWitnessChain : List DepthOrder := [[(0,9),(0,10),(0,11),(1,8),(1,9),(2,7),(2,8),(3,6),(3,7),(4,5),(5,7)],[(0,9),(0,10),(1,8),(1,9),(2,7),(2,8),(3,6),(3,7),(4,5),(5,7)],[(0,9),(1,8),(1,9),(2,7),(2,8),(3,6),(3,7),(4,5),(5,7)],[(0,7),(0,8),(1,6),(1,7),(2,5),(2,6),(3,4),(4,6)],[(0,7),(1,6),(1,7),(2,5),(2,6),(3,4),(4,6)],[(0,5),(0,6),(1,4),(1,5),(2,3),(3,5)],[(0,5),(1,4),(1,5),(2,3),(3,5)],[(0,3),(0,4),(1,2),(2,4)]]
def nestedWitnessHoles : List Nat := [10,10,0,8,0,6,0]

def deletionChainCheck : List DepthOrder → List Nat → Bool
  | [_],[] => true
  | a::b::es,h::hs => deletable a h && decide
      (sort (fun x y => x.1<y.1 || (x.1=y.1 && x.2≤y.2)) (eraseVertex a h)=b) &&
      deletionChainCheck (b::es) hs
  | _,_ => false

theorem nestedWitness_seven_steps :
    nestedWitnessChain.length=8 ∧ nestedWitnessHoles.length=7 ∧
    deletionChainCheck nestedWitnessChain nestedWitnessHoles=true := by decide +kernel

theorem nestedWitness_chain_graphs :
    (nestedWitnessChain.all fun es =>
      (GraphFixture.mk (sort (fun a b => distance a.1 a.2≤distance b.1 b.2) es)).valid)=true := by decide +kernel


end ExactPath.FiniteReport
