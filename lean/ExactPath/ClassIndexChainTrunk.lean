import ExactPath.ClassIndexChainConverse

namespace ExactPath

/-- A specified trunk link followed by the side arm at the next junction.
Lengths are edge counts in the target tree, not orders of partition pieces. -/
structure TrunkArmStep where
  trunkLength : ℕ
  trunkPositive : 0 < trunkLength
  sideLength : ℕ
  sidePositive : 0 < sideLength

/-- Insert the actual internal vertices of a trunk link, leaving the far
internal vertex as root. -/
def trunkInterior (R : ChainRoot) (length : ℕ) (h : 1 < length) : ChainRoot where
  V := R.V ⊕ Fin (length-1)
  graph := bridgeGraph R.graph (SimpleGraph.pathGraph (length-1)) R.root (pathFirst (by omega))
  root := .inr (pathLast (by omega))

/-- Add the next junction and its specified side path. Its first vertex is
exactly the new junction; the new bridge is the last edge of the trunk link. -/
def plantJunction (R : ChainRoot) (sideLength : ℕ) : ChainRoot where
  V := R.V ⊕ Fin (sideLength+1)
  graph := bridgeGraph R.graph (SimpleGraph.pathGraph (sideLength+1)) R.root (pathFirst (by omega))
  root := .inr (pathFirst (by omega))

/-- Direct target-tree construction from the physical branch lengths.
A unit trunk link is one edge between junctions and has no internal vertices. -/
def extendTrunk (R : ChainRoot) (s : TrunkArmStep) : ChainRoot :=
  if h : s.trunkLength = 1 then plantJunction R s.sideLength
  else plantJunction (trunkInterior R s.trunkLength (by have := s.trunkPositive; omega)) s.sideLength

def prescribedTrunk : ChainRoot → List TrunkArmStep → ChainRoot
  | R, [] => R
  | R, s :: ss => prescribedTrunk (extendTrunk R s) ss

/-- The partition generated from the physical target lengths. -/
def TrunkArmStep.pieces (s : TrunkArmStep) : List ChainPathPiece :=
  trunkConnectorPieces s.trunkLength s.trunkPositive ++ [ChainPathPiece.sideArm s.sideLength]

def trunkPieces : List TrunkArmStep → List ChainPathPiece
  | [] => []
  | s :: ss => s.pieces ++ trunkPieces ss

 theorem assemblePathChain_append (R : ChainRoot) (ps qs : List ChainPathPiece) :
    assemblePathChain R (ps ++ qs) = assemblePathChain (assemblePathChain R ps) qs := by
  induction ps generalizing R with
  | nil => rfl
  | cons p ps ih => exact ih (p.attach R)

/-- Explicit identification of one prescribed trunk extension with its class
interval partition. This is a proved equality of actual rooted graphs. -/
theorem extendTrunk_eq_partition (R : ChainRoot) (s : TrunkArmStep) :
    extendTrunk R s = assemblePathChain R s.pieces := by
  by_cases h : s.trunkLength = 1
  · simp [extendTrunk, TrunkArmStep.pieces, trunkConnectorPieces, h,
      assemblePathChain, ChainPathPiece.attach, ChainPathPiece.sideArm,
      ChainPathPiece.output, plantJunction]
  · simp [extendTrunk, TrunkArmStep.pieces, trunkConnectorPieces, h,
      assemblePathChain, ChainPathPiece.attach, ChainPathPiece.sideArm,
      ChainPathPiece.connector, ChainPathPiece.output, plantJunction, trunkInterior]

/-- Transport of the full partition to the independently length-specified
trunk graph, for any number and ordering of junctions. -/
theorem prescribedTrunk_eq_partition (R : ChainRoot) (ss : List TrunkArmStep) :
    prescribedTrunk R ss = assemblePathChain R (trunkPieces ss) := by
  induction ss generalizing R with
  | nil => rfl
  | cons s ss ih =>
    change prescribedTrunk (extendTrunk R s) ss = assemblePathChain R (s.pieces ++ trunkPieces ss)
    rw [ih, assemblePathChain_append, extendTrunk_eq_partition]

/-- Exact index test on the prescribed physical side-arm/trunk tree, with
no graph-isomorphism hypothesis or labeling oracle supplied by the caller. -/
theorem prescribed_sideArm_trunk_alpha (firstSide t : ℕ) (ss : List TrunkArmStep)
    (hfirst : AllowedPathEndpoint (firstSide+1) t)
    (htests : PathChainTests (trunkPieces ss) (firstSide/2-t)) :
    Alpha (prescribedTrunk (initialSideArm firstSide) ss).graph := by
  rw [prescribedTrunk_eq_partition]
  exact sideArm_chain_alpha firstSide t (trunkPieces ss) hfirst htests

/-- Attach a terminal exterior path with precisely `length` edges, excluding
the existing junction from the new path's vertex set. -/
def attachExterior (R : ChainRoot) (length : ℕ) (h : 0 < length) : ChainRoot where
  V := R.V ⊕ Fin length
  graph := bridgeGraph R.graph (SimpleGraph.pathGraph length) R.root (pathFirst h)
  root := .inr (pathLast h)

 theorem attachExterior_eq_piece (R : ChainRoot) (length : ℕ) (h : 0 < length) :
    attachExterior R length h = (ChainPathPiece.exterior length h).attach R := rfl

/-- Both exterior pieces can be included in the same exact test. -/
theorem prescribed_trunk_with_exteriors_alpha
    (leftLength firstSide rightLength t : ℕ) (ss : List TrunkArmStep)
    (hl : AllowedPathEndpoint leftLength t) (hr : 0 < rightLength)
    (htests : PathChainTests
      (ChainPathPiece.sideArm firstSide :: trunkPieces ss ++
        [ChainPathPiece.exterior rightLength hr]) t) :
    Alpha (attachExterior
      (prescribedTrunk (plantJunction (initialExterior leftLength hl.pos) firstSide) ss)
      rightLength hr).graph := by
  have h := exterior_chain_alpha leftLength t
    (ChainPathPiece.sideArm firstSide :: trunkPieces ss ++
      [ChainPathPiece.exterior rightLength hr]) hl htests
  change Alpha (assemblePathChain
    ((ChainPathPiece.sideArm firstSide).attach (initialExterior leftLength hl.pos))
    (trunkPieces ss ++ [ChainPathPiece.exterior rightLength hr])).graph at h
  rw [assemblePathChain_append] at h
  rw [prescribedTrunk_eq_partition, attachExterior_eq_piece]
  exact h

/-- The constructed graphs are trees, not merely graphs admitting alpha
indexings. Every added path is joined by precisely one bridge. -/
theorem assemblePathChain_isTree (R : ChainRoot) (ps : List ChainPathPiece)
    (hR : R.graph.IsTree) : (assemblePathChain R ps).graph.IsTree := by
  induction ps generalizing R with
  | nil => exact hR
  | cons p ps ih =>
    apply ih
    exact bridgeGraph_isTree _ _ _ _ hR (pathGraph_isTree p.order p.positive)

theorem prescribed_sideArm_trunk_isTree (firstSide : ℕ) (ss : List TrunkArmStep) :
    (prescribedTrunk (initialSideArm firstSide) ss).graph.IsTree := by
  rw [prescribedTrunk_eq_partition]
  exact assemblePathChain_isTree _ _ (pathGraph_isTree (firstSide+1) (by omega))

/-- The source's test, expressed directly in physical link and arm lengths.
The index arriving at the next junction is unchanged across its connector. -/
def TrunkIndexTests : List TrunkArmStep → ℕ → Prop
  | [], _ => True
  | s :: ss, t =>
      (s.trunkLength = 1 ∨ AllowedPathEndpoint (s.trunkLength-1) t) ∧
      AllowedPathEndpoint (s.sideLength+1) t ∧
      TrunkIndexTests ss (s.sideLength/2-t)

 theorem trunk_step_tests (s : TrunkArmStep) (ps : List ChainPathPiece) (t : ℕ) :
    PathChainTests (s.pieces ++ ps) t ↔
      (s.trunkLength = 1 ∨ AllowedPathEndpoint (s.trunkLength-1) t) ∧
      AllowedPathEndpoint (s.sideLength+1) t ∧
      PathChainTests ps (s.sideLength/2-t) := by
  have hdiv : (s.sideLength+1+1)/2-1-t = s.sideLength/2-t := by omega
  by_cases h : s.trunkLength = 1
  · simp [TrunkArmStep.pieces, trunkConnectorPieces, h, PathChainTests,
      ChainPathPiece.sideArm, ChainPathPiece.nextIndex, hdiv]
  · simp [TrunkArmStep.pieces, trunkConnectorPieces, h, PathChainTests,
      ChainPathPiece.connector, ChainPathPiece.sideArm, ChainPathPiece.nextIndex, hdiv]

 theorem trunk_tests_iff_partition (ss : List TrunkArmStep) (t : ℕ) :
    PathChainTests (trunkPieces ss) t ↔ TrunkIndexTests ss t := by
  induction ss generalizing t with
  | nil => rfl
  | cons s ss ih =>
    simp only [trunkPieces, trunk_step_tests, TrunkIndexTests, ih]

/-- Alpha labeling of the prescribed target from the arm-index recurrence and
precisely the nonempty interior connector tests. -/
theorem prescribed_trunk_alpha_exact_tests (firstSide t : ℕ) (ss : List TrunkArmStep)
    (hfirst : AllowedPathEndpoint (firstSide+1) t)
    (htests : TrunkIndexTests ss (firstSide/2-t)) :
    Alpha (prescribedTrunk (initialSideArm firstSide) ss).graph :=
  prescribed_sideArm_trunk_alpha firstSide t ss hfirst
    ((trunk_tests_iff_partition _ _).mpr htests)

/-- The monotone odd-arm/even-connector hypotheses, with the previous arm's
half-length carried through the list. Unit links remain allowed. -/
def MonotoneOddTrunk : ℕ → List TrunkArmStep → Prop
  | _, [] => True
  | h, s :: ss => ∃ h', s.sideLength = 2*h'+1 ∧ h ≤ h' ∧
      (s.trunkLength = 1 ∨ ∃ width, s.trunkLength-1 = 2*width ∧ h+1 ≤ width) ∧
      MonotoneOddTrunk h' ss

 theorem monotone_odd_trunk_tests (h t : ℕ) (ss : List TrunkArmStep)
    (hm : MonotoneOddTrunk h ss) (ht : t ≤ h) : TrunkIndexTests ss t := by
  induction ss generalizing h t with
  | nil => trivial
  | cons s ss ih =>
    obtain ⟨h', harm, hmono, hconn, htail⟩ := hm
    refine ⟨?_, ?_, ?_⟩
    · rcases hconn with hunit | ⟨width, hwidth, hbound⟩
      · exact Or.inl hunit
      · exact Or.inr (hwidth ▸ evenConnector_allowed width h t hbound ht)
    · rw [harm]
      exact oddArm_allowed h' t (ht.trans hmono)
    · apply ih h' _ htail
      rw [harm]
      omega

/-- The source's unbounded monotone family admits actual alpha labelings.
There is no bound on the number, sizes, or ratios of the side arms. -/
theorem monotone_odd_trunk_alpha (h : ℕ) (ss : List TrunkArmStep)
    (hm : MonotoneOddTrunk h ss) :
    Alpha (prescribedTrunk (initialSideArm (2*h+1)) ss).graph := by
  apply prescribed_trunk_alpha_exact_tests (2*h+1) 0 ss (oddArm_allowed h 0 (by omega))
  apply monotone_odd_trunk_tests h _ ss hm
  omega

 theorem PathChainTests_append (ps qs : List ChainPathPiece) (t : ℕ) :
    PathChainTests (ps ++ qs) t ↔
      PathChainTests ps t ∧ PathChainTests qs (pathChainFinalIndex ps t) := by
  induction ps generalizing t with
  | nil => simp [PathChainTests, pathChainFinalIndex]
  | cons p ps ih => simp [PathChainTests, pathChainFinalIndex, ih, and_assoc]

def trunkFinalIndex : List TrunkArmStep → ℕ → ℕ
  | [], t => t
  | s :: ss, t => trunkFinalIndex ss (s.sideLength/2-t)

 theorem pathChainFinalIndex_append (ps qs : List ChainPathPiece) (t : ℕ) :
    pathChainFinalIndex (ps ++ qs) t =
      pathChainFinalIndex qs (pathChainFinalIndex ps t) := by
  induction ps generalizing t with
  | nil => rfl
  | cons p ps ih => exact ih (p.nextIndex t)

 theorem trunkFinalIndex_partition (ss : List TrunkArmStep) (t : ℕ) :
    pathChainFinalIndex (trunkPieces ss) t = trunkFinalIndex ss t := by
  induction ss generalizing t with
  | nil => rfl
  | cons s ss ih =>
    rw [trunkPieces, pathChainFinalIndex_append, ih]
    have hdiv : (s.sideLength+1+1)/2-1-t = s.sideLength/2-t := by omega
    by_cases h : s.trunkLength = 1 <;>
      simp [TrunkArmStep.pieces, trunkConnectorPieces, h, pathChainFinalIndex,
        ChainPathPiece.connector, ChainPathPiece.sideArm, ChainPathPiece.nextIndex,
        hdiv, trunkFinalIndex]

/-- Fully physical branch-length test including both exterior paths. The
right exterior receives the final value of exactly the stated recurrence. -/
theorem prescribed_trunk_exterior_exact_tests
    (leftLength firstSide rightLength t : ℕ) (ss : List TrunkArmStep)
    (hl : AllowedPathEndpoint leftLength t)
    (hf : AllowedPathEndpoint (firstSide+1) t)
    (ht : TrunkIndexTests ss (firstSide/2-t))
    (hr : AllowedPathEndpoint rightLength (trunkFinalIndex ss (firstSide/2-t))) :
    Alpha (attachExterior
      (prescribedTrunk (plantJunction (initialExterior leftLength hl.pos) firstSide) ss)
      rightLength hr.pos).graph := by
  apply prescribed_trunk_with_exteriors_alpha leftLength firstSide rightLength t ss hl hr.pos
  change AllowedPathEndpoint (firstSide+1) t ∧
    PathChainTests (trunkPieces ss ++ [ChainPathPiece.exterior rightLength hr.pos])
      ((ChainPathPiece.sideArm firstSide).nextIndex t)
  refine ⟨hf, ?_⟩
  rw [ChainPathPiece.sideArm_next, PathChainTests_append]
  refine ⟨(trunk_tests_iff_partition _ _).mpr ht, ?_⟩
  rw [trunkFinalIndex_partition]
  exact ⟨hr, trivial⟩

end ExactPath
