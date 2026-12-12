import ExactPath.OrderedBranchEncoding

namespace ExactPath

/-- The same attachment using the original leaf vertex and the standard
`subdivideEdge` construction, adding only the internal vertices. -/
def OrderedBranchTarget.attachConventional (T : OrderedBranchTarget) (s : OrderedBranchStep) :
    OrderedBranchTarget where
  V := (T.V ⊕ Fin 1) ⊕ Fin (2*s.width-1)
  graph := subdivideEdge (orderedBranchLeafGraph T.graph (T.tip s.parent))
    (.inl (T.tip s.parent)) (.inr 0) (2*s.width-1)
  root := .inl (.inl T.root)
  tip := fun i => match i with
    | 0 => .inl (.inr 0)
    | n+1 => .inl (.inl (T.tip n))

/-- Isomorphisms retain every marked original root and distal vertex. -/
structure OrderedBranchIso (T U : OrderedBranchTarget) where
  graphIso : T.graph ≃g U.graph
  root_eq : graphIso T.root = U.root
  tip_eq : ∀ i, graphIso (T.tip i) = U.tip i

namespace OrderedBranchIso

def refl (T : OrderedBranchTarget) : OrderedBranchIso T T :=
  ⟨SimpleGraph.Iso.refl, rfl, fun _ => rfl⟩

def trans {T U W : OrderedBranchTarget} (e : OrderedBranchIso T U)
    (f : OrderedBranchIso U W) : OrderedBranchIso T W where
  graphIso := e.graphIso.trans f.graphIso
  root_eq := by change f.graphIso (e.graphIso T.root) = _; rw [e.root_eq, f.root_eq]
  tip_eq i := by change f.graphIso (e.graphIso (T.tip i)) = _; rw [e.tip_eq, f.tip_eq]

def reset {T U : OrderedBranchTarget} (e : OrderedBranchIso T U) :
    OrderedBranchIso T.reset U.reset := ⟨e.graphIso, e.root_eq, fun _ => e.root_eq⟩

def attach {T U : OrderedBranchTarget} (e : OrderedBranchIso T U) (s : OrderedBranchStep) :
    OrderedBranchIso (T.attach s) (U.attach s) where
  graphIso :=
    { toEquiv := e.graphIso.toEquiv.sumCongr (Equiv.refl _)
      map_rel_iff' := by
        intro x y
        change (U.attach s).graph.Adj (Sum.map e.graphIso id x) (Sum.map e.graphIso id y) ↔
          (T.attach s).graph.Adj x y
        cases x <;> cases y <;>
          simp [OrderedBranchTarget.attach, e.graphIso.map_adj_iff, ← e.tip_eq s.parent] }
  root_eq := congrArg Sum.inl e.root_eq
  tip_eq i := by cases i with
    | zero => rfl
    | succ i => exact congrArg Sum.inl (e.tip_eq i)

end OrderedBranchIso

/-- The leaf-subdivision identification, now for a positive physical length. -/
def orderedBranchLeafSubdivisionIsoLength {V : Type*} (G : SimpleGraph V)
    (r : V) (n : ℕ) (hn : 0<n) :
    subdivideEdge (orderedBranchLeafGraph G r) (.inl r) (.inr 0) (n-1) ≃g
      bridgeGraph G (SimpleGraph.pathGraph n) r (pathFirst hn) := by
  cases n with
  | zero => omega
  | succ k => exact orderedBranchLeafSubdivisionIso G r k

@[simp] theorem orderedBranchLeafSubdivisionIsoLength_old {V : Type*}
    (G : SimpleGraph V) (r : V) (n : ℕ) (hn : 0<n) (v : V) :
    orderedBranchLeafSubdivisionIsoLength G r n hn (.inl (.inl v)) = .inl v := by
  cases n with
  | zero => omega
  | succ k => rfl

@[simp] theorem orderedBranchLeafSubdivisionIsoLength_leaf {V : Type*}
    (G : SimpleGraph V) (r : V) (n : ℕ) (hn : 0<n) :
    orderedBranchLeafSubdivisionIsoLength G r n hn (.inl (.inr 0)) =
      .inr (pathLast hn) := by
  cases n with
  | zero => omega
  | succ k => rfl

/-- Explicit actual-graph identification of conventional edge subdivision
and the path-packet construction, preserving the original endpoints. -/
def orderedBranchConventionalIso (T : OrderedBranchTarget) (s : OrderedBranchStep) :
    OrderedBranchIso (T.attachConventional s) (T.attach s) where
  graphIso := orderedBranchLeafSubdivisionIsoLength T.graph (T.tip s.parent)
    (2*s.width) (by have := s.positive; omega)
  root_eq := orderedBranchLeafSubdivisionIsoLength_old _ _ _ _ _
  tip_eq i := by
    cases i with
    | zero => exact orderedBranchLeafSubdivisionIsoLength_leaf _ _ _ _
    | succ i => exact orderedBranchLeafSubdivisionIsoLength_old _ _ _ _ _

def OrderedBranchTarget.growConventional : OrderedBranchTarget → List OrderedBranchStep → OrderedBranchTarget
  | T, [] => T
  | T, s::ss => (T.attachConventional s).growConventional ss

def OrderedBranchIso.grow {T U : OrderedBranchTarget} (e : OrderedBranchIso T U)
    (ss : List OrderedBranchStep) : OrderedBranchIso (T.grow ss) (U.grow ss) := by
  induction ss generalizing T U with
  | nil => exact e
  | cons s ss ih => exact ih (e.attach s)

def orderedBranchGrowConventionalIso (T : OrderedBranchTarget) (ss : List OrderedBranchStep) :
    OrderedBranchIso (T.growConventional ss) (T.grow ss) := by
  induction ss generalizing T with
  | nil => exact .refl T
  | cons s ss ih =>
    exact (ih (T.attachConventional s)).trans
      ((orderedBranchConventionalIso T s).grow ss)

/-- Conventional original-endpoint-preserving tree with specified edge
subdivisions on both sides. -/
def orderedBranchConventionalTree (a : ℕ) (ha : 0<a)
    (right left : List OrderedBranchStep) : OrderedBranchTarget :=
  (((orderedBranchCentral a ha).growConventional right).reset).growConventional left

def orderedBranchConventionalTreeIso (a : ℕ) (ha : 0<a)
    (right left : List OrderedBranchStep) :
    OrderedBranchIso (orderedBranchConventionalTree a ha right left)
      (orderedBranchTree a ha right left) := by
  have e := (orderedBranchGrowConventionalIso (orderedBranchCentral a ha) right).reset
  exact (orderedBranchGrowConventionalIso _ left).trans (e.grow left)

/-- No target-isomorphism or labeling provider is required: the isomorphism
from conventional edge subdivision is constructed internally. -/
theorem orderedBranchConventional_balanced_alpha (a : ℕ) (ha : 0<a)
    (right left : List OrderedBranchStep)
    (hr : (orderedBranchRightHistory a).admissible right)
    (hl : orderedBranchLeftHistory.admissible left) :
    ∃ F : AlphaLabeling (orderedBranchConventionalTree a ha right left).graph
      (2*(a+orderedBranchWidth right+orderedBranchWidth left)-1),
      F.cut = a+orderedBranchWidth right+orderedBranchWidth left := by
  obtain ⟨F, hF⟩ := orderedBranch_ancestor_balanced_alpha a ha right left hr hl
  exact ⟨F.pullback (orderedBranchConventionalTreeIso a ha right left).graphIso, hF⟩

end ExactPath
