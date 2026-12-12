import ExactPath.FiniteReportGraphData

/-! Independent finite source constructions. These definitions describe the
unlabelled trees requested by the regression inputs, without consulting the
extracted output edges or the Python interpreter. -/
namespace ExactPath.FiniteReport

abbrev SourceEdge := Nat × Nat

def sourcePath (base size : Nat) : List SourceEdge :=
  (List.range (size-1)).map fun i => (base+i,base+i+1)

def sourceSeedSize (kind : Nat) : Nat := if kind=0 then 2 else 3
def sourceSeedMark (kind : Nat) : Nat := if kind=2 then 2 else if kind=3 then 1 else 0
def sourceSeed (base kind : Nat) : List SourceEdge :=
  [(base,base+1)] ++ if kind=0 then [] else [(base,base+2)]

/-- An arm has a connector of `length` edges followed by the indicated marked
seed. Seed kinds0,1,2 are exactly the source's three choices; kind3 is the
high-side marked three-vertex seed in the decorated test. -/
structure SourceArm where
  length : Nat
  seedKind : Nat
  parent : Nat
  deriving DecidableEq

def sourceArmEdges (base : Nat) (a : SourceArm) : List SourceEdge :=
  let seedBase := base+a.length-1
  let mark := seedBase+sourceSeedMark a.seedKind
  sourceSeed seedBase a.seedKind ++
    if a.length≤1 then [(a.parent,mark)]
    else [(a.parent,base)] ++ sourcePath base (a.length-1) ++ [(base+a.length-2,mark)]

def sourceArms (base : Nat) : List SourceArm → List SourceEdge
  | [] => []
  | a::as => sourceArmEdges base a ++
      sourceArms (base+a.length-1+sourceSeedSize a.seedKind) as

/-- A path arm adds `size` new vertices to an existing vertex. -/
def sourcePathArms (base : Nat) : List (Nat × Nat) → List SourceEdge
  | [] => []
  | (size,parent)::as => [(parent,base)] ++ sourcePath base size ++ sourcePathArms (base+size) as

def sourceZigzag (cut : Nat) : List Nat :=
  (List.range cut).flatMap fun i => [i,2*cut-1-i]

def sourceSuccessive : List Nat → List SourceEdge
  | [] => []
  | [_] => []
  | a::b::xs => (a,b)::sourceSuccessive (b::xs)

/-- The chain script's path pieces, including omitted zero end pieces and
connectors of length one. The Boolean says which endpoint is used next. -/
def sourceChainPieces (sides connectors : List Nat) : List (Nat × Bool) :=
  match sides with
  | [] => []
  | d::ds => (d+1,false)::
    ((if connectors.headD 0>1 then [(connectors.headD 0-1,true)] else []) ++
      sourceChainPieces ds connectors.tail)

def sourceChainEdges (base previous : Nat) : List (Nat × Bool) → List SourceEdge
  | [] => []
  | (size,exitTip)::ps =>
      (if base=0 then [] else [(previous,base)]) ++ sourcePath base size ++
      sourceChainEdges (base+size) (if exitTip then base+size-1 else base) ps

/-- Parent0 means the abstract root; parent(p+1) means the tip of packet p.
Every packet, including the first one, has exactly twice its width vertices. -/
def sourceOrderedEdges (base : Nat) (ends : List Nat) : List Nat → List Nat → List SourceEdge
  | _,[] => []
  | parents,w::ws =>
      let p := parents.headD 0
      let previous := if p=0 then 0 else ends.getD (p-1) 0
      (if base=0 then [] else [(previous,base)]) ++ sourcePath base (2*w) ++
      sourceOrderedEdges (base+2*w) (ends++[base+2*w-1]) parents.tail ws

structure SourceLink where
  u : Nat
  eu : Bool
  v : Nat
  ev : Bool
  deriving DecidableEq

def sourcePacketPaths (base : Nat) : List Nat → List SourceEdge
  | [] => []
  | n::ns => sourcePath base n ++ sourcePacketPaths (base+n) ns

def sourcePacketEnd (sizes : List Nat) (v : Nat) (e : Bool) : Nat :=
  (sizes.take v).sum + if e then sizes.getD v 0-1 else 0

def sourcePacketEdges (sizes : List Nat) (links : List SourceLink) : List SourceEdge :=
  sourcePacketPaths 0 sizes ++ links.map fun l =>
    (sourcePacketEnd sizes l.u l.eu,sourcePacketEnd sizes l.v l.ev)

inductive SourceInput where
  | many (arms : List SourceArm)
  | decorated (parents : List Nat)
  | close (decoratedSeed : Bool) (arms : List (Nat × Nat))
  | chain (sides connectors : List Nat) (left right : Nat)
  | ordered (parents widths : List Nat)
  | packets (sizes : List Nat) (links : List SourceLink)
  deriving DecidableEq

def SourceInput.edges : SourceInput → List SourceEdge
  | .many as => [(0,1),(0,2)] ++ sourceArms 3
      (match as with | [] => [] | a::as => {a with parent := 0}::as)
  | .decorated parents => sourceSuccessive (sourceZigzag 8) ++
      sourceArms 16 [⟨29,0,parents.getD 0 0⟩,⟨29,1,parents.getD 1 0⟩,⟨29,3,parents.getD 2 0⟩]
  | .close dec as =>
      (if dec then [(0,1),(1,2),(0,3),(3,4),(0,5),(5,6),(0,7)] ++ sourcePath 7 25
       else [(0,7),(1,7),(1,6),(2,6),(2,5),(3,5),(3,4)]) ++
      sourcePathArms (if dec then 32 else 8) as
  | .chain ds cs left right => sourceChainEdges 0 0
      ((if left=0 then [] else [(left,true)]) ++ sourceChainPieces ds cs ++
        (if right=0 then [] else [(right,true)]))
  | .ordered parents widths => sourceOrderedEdges 0 [] parents widths
  | .packets sizes links => sourcePacketEdges sizes links

def SourceInput.order : SourceInput → Nat
  | .many as => 3+(as.map fun a => a.length-1+sourceSeedSize a.seedKind).sum
  | .decorated _ => 108
  | .close dec as => (if dec then 32 else 8)+(as.map Prod.fst).sum
  | .chain ds cs left right => left+right+
      ((sourceChainPieces ds cs).map Prod.fst).sum
  | .ordered _ widths => 2*widths.sum
  | .packets sizes _ => sizes.sum

/-- All finite maps are interpreted on the actual bounded vertex set. -/
def sourceMapVal (n : Nat) (ranks : List Nat) (v : Nat) : Nat :=
  ranks.getD (v%(n+1)) 0 % (n+1)

def sourceMapEdges (n : Nat) (ranks : List Nat) (es : List SourceEdge) : List SourceEdge :=
  es.map fun e => (sourceMapVal n ranks e.1,sourceMapVal n ranks e.2)

def sourceOrient (e : SourceEdge) : SourceEdge := (min e.1 e.2,max e.1 e.2)
def sourceNormalize (es : List SourceEdge) : List SourceEdge :=
  sort (fun a b => decide (distance a.1 a.2≤distance b.1 b.2)) (es.map sourceOrient)

def SourceInverse (n : Nat) (ranks inverse : List Nat) : Prop :=
  ∀ i : Fin (n+1),sourceMapVal n inverse (sourceMapVal n ranks i.val)=i.val
instance (n : Nat) (ranks inverse : List Nat) : Decidable (SourceInverse n ranks inverse) := by
  unfold SourceInverse; infer_instance

def sourceParentEdges (n : Nat) (parents : List Nat) : List SourceEdge :=
  (List.range n).map fun i => (parents.getD i 0,i+1)

structure SourceCertificate where
  input : SourceInput
  ranks : List Nat
  inverse : List Nat
  treeParents : List Nat
  treeRanks : List Nat
  treeInverse : List Nat
  deriving DecidableEq

/-- Both equalities are complete edge-set checks. The first connects the named
input construction to the literal graceful graph. The second provides an
independent earlier-parent spanning tree and hence genuine treehood. -/
def SourceCertificate.Valid (C : SourceCertificate) (F : GraphFixture) : Prop :=
  C.input.order=F.edges.length+1 ∧
  (∀ e∈C.input.edges,e.1<C.input.order ∧ e.2<C.input.order) ∧
  SourceInverse F.edges.length C.ranks C.inverse ∧
  sourceNormalize (sourceMapEdges F.edges.length C.ranks C.input.edges)=F.edges ∧
  C.treeParents.length=F.edges.length ∧
  (∀ i : Fin F.edges.length,C.treeParents.getD i.val 0<i.val+1) ∧
  SourceInverse F.edges.length C.treeRanks C.treeInverse ∧
  sourceNormalize (sourceMapEdges F.edges.length C.treeRanks
    (sourceParentEdges F.edges.length C.treeParents))=F.edges
instance sourceCertificateValidDecidable (C : SourceCertificate) (F : GraphFixture) : Decidable (C.Valid F) := by
  unfold SourceCertificate.Valid; infer_instance

end ExactPath.FiniteReport
