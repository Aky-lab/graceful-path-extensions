import ExactPath.ClassIndexChainPaths

namespace ExactPath

/-- A rooted actual graph, used to retain the current trunk attachment vertex. -/
structure ChainRoot where
  V : Type
  graph : SimpleGraph V
  root : V

/-- A path piece attaches by its first endpoint. `sameTip` selects whether
subsequent attachments use that same endpoint or the opposite endpoint. -/
structure ChainPathPiece where
  order : ℕ
  positive : 0 < order
  sameTip : Bool

namespace ChainPathPiece

def output (p : ChainPathPiece) : Fin p.order :=
  if p.sameTip then pathFirst p.positive else pathLast p.positive

def nextIndex (p : ChainPathPiece) (t : ℕ) : ℕ :=
  if p.sameTip then (p.order+1)/2-1-t else t

def attach (p : ChainPathPiece) (R : ChainRoot) : ChainRoot where
  V := R.V ⊕ Fin p.order
  graph := bridgeGraph R.graph (SimpleGraph.pathGraph p.order) R.root (pathFirst p.positive)
  root := .inr p.output

/-- A junction plus its side arm, with both trunk links at the junction. -/
def sideArm (d : ℕ) : ChainPathPiece := ⟨d+1, by omega, true⟩

/-- The internal vertices of a trunk link; this exists only when the link
has length at least two. A unit link is represented by no connector piece. -/
def connector (length : ℕ) (h : 1 < length) : ChainPathPiece :=
  ⟨length-1, by omega, false⟩

/-- An exterior terminal path excludes the junction and has order equal to
its edge length. -/
def exterior (length : ℕ) (h : 0 < length) : ChainPathPiece := ⟨length, h, false⟩

@[simp] theorem sideArm_next (d t : ℕ) : (sideArm d).nextIndex t = d/2-t := by
  simp [sideArm, nextIndex]
  omega

 theorem attach_indexing (p : ChainPathPiece) (R : ChainRoot)
    {a b t : ℕ} (f : AlphaIndexing R.graph a b)
    (hr : classDeficit (f.vertex R.root) = t) (ht : AllowedPathEndpoint p.order t) :
    ∃ A B, ∃ F : AlphaIndexing (p.attach R).graph A B,
      classDeficit (F.vertex (p.attach R).root) = p.nextIndex t := by
  obtain ⟨g, hin, hfirst, hlast⟩ := exists_path_ports p.order t ht
  obtain ⟨A, B, F, hF⟩ := append_oriented_piece f g R.root
    (pathFirst p.positive) p.output (hr.trans hin.symm)
  refine ⟨A, B, F, ?_⟩
  change classDeficit (F.vertex (.inr p.output)) = p.nextIndex t
  rw [hF]
  cases hb : p.sameTip <;> simp [output, nextIndex, hb, hfirst, hlast]

end ChainPathPiece

/-- Literal iteration of disjoint path attachment by prescribed bridge edges. -/
def assemblePathChain : ChainRoot → List ChainPathPiece → ChainRoot
  | R, [] => R
  | R, p :: ps => assemblePathChain (p.attach R) ps

/-- All endpoint tests, with the propagated index computed rather than guessed. -/
def PathChainTests : List ChainPathPiece → ℕ → Prop
  | [], _ => True
  | p :: ps, t => AllowedPathEndpoint p.order t ∧ PathChainTests ps (p.nextIndex t)

def pathChainFinalIndex : List ChainPathPiece → ℕ → ℕ
  | [], t => t
  | p :: ps, t => pathChainFinalIndex ps (p.nextIndex t)

/-- The explicit tests produce an indexing of the actual iterated bridge graph.
This includes any number of same-tip side arms and opposite-tip connector
pieces, arbitrary parity, and singleton connector or exterior pieces. -/
theorem assemblePathChain_indexing (R : ChainRoot) (ps : List ChainPathPiece)
    {a b t : ℕ} (f : AlphaIndexing R.graph a b)
    (hr : classDeficit (f.vertex R.root) = t) (ht : PathChainTests ps t) :
    ∃ A B, ∃ F : AlphaIndexing (assemblePathChain R ps).graph A B,
      classDeficit (F.vertex (assemblePathChain R ps).root) = pathChainFinalIndex ps t := by
  induction ps generalizing R a b t with
  | nil => exact ⟨a, b, f, hr⟩
  | cons p ps ih =>
    obtain ⟨hp, hps⟩ := ht
    obtain ⟨A, B, F, hF⟩ := p.attach_indexing R f hr hp
    exact ih (p.attach R) F hF hps

 theorem assemblePathChain_alpha (R : ChainRoot) (ps : List ChainPathPiece)
    {a b t : ℕ} (f : AlphaIndexing R.graph a b)
    (hr : classDeficit (f.vertex R.root) = t) (ht : PathChainTests ps t) :
    Alpha (assemblePathChain R ps).graph := by
  obtain ⟨A, B, F, _⟩ := assemblePathChain_indexing R ps f hr ht
  exact F.alpha

/-- Initial side-arm piece when no exterior path precedes the first junction. -/
def initialSideArm (d : ℕ) : ChainRoot where
  V := Fin (d+1)
  graph := SimpleGraph.pathGraph (d+1)
  root := pathFirst (by omega)

/-- Initial exterior path, whose far tip is the attachment to the first junction. -/
def initialExterior (length : ℕ) (h : 0 < length) : ChainRoot where
  V := Fin length
  graph := SimpleGraph.pathGraph length
  root := pathLast h

/-- Complete construction with no left exterior piece. The first arm consumes
`t₁` and supplies `floor(d₁/2)-t₁` to the remaining literal chain. -/
theorem sideArm_chain_alpha (d t : ℕ) (ps : List ChainPathPiece)
    (ht : AllowedPathEndpoint (d+1) t)
    (hps : PathChainTests ps (d/2-t)) :
    Alpha (assemblePathChain (initialSideArm d) ps).graph := by
  obtain ⟨F, _, hroot, _⟩ := exists_path_ports (d+1) t ht
  apply assemblePathChain_alpha (initialSideArm d) ps F (t := d/2-t) _ hps
  change classDeficit (F.vertex (pathFirst ht.pos)) = d/2-t
  rw [hroot]
  omega

/-- Complete construction with a nonempty left exterior piece. The endpoint
index is its outgoing deficit and is passed directly into the first junction. -/
theorem exterior_chain_alpha (length t : ℕ) (ps : List ChainPathPiece)
    (ht : AllowedPathEndpoint length t) (hps : PathChainTests ps t) :
    Alpha (assemblePathChain (initialExterior length ht.pos) ps).graph := by
  obtain ⟨F, _, _, hroot⟩ := exists_path_ports length t ht
  exact assemblePathChain_alpha (initialExterior length ht.pos) ps F hroot hps

/-- The connector partition omits the piece precisely for a unit trunk edge. -/
def trunkConnectorPieces (length : ℕ) (h : 0 < length) : List ChainPathPiece :=
  if hh : length = 1 then [] else [ChainPathPiece.connector length (by omega)]

@[simp] theorem trunkConnectorPieces_unit : trunkConnectorPieces 1 (by omega) = [] := by
  simp [trunkConnectorPieces]

theorem trunkConnectorPieces_long (length : ℕ) (h : 1 < length) :
    trunkConnectorPieces length (by omega) = [ChainPathPiece.connector length h] := by
  simp [trunkConnectorPieces, show length ≠ 1 by omega]

end ExactPath
