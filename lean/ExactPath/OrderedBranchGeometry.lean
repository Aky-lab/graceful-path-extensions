import ExactPath.OrderedBranchAncestors

namespace ExactPath

/-- The whole newly subdivided edge, including its old parent endpoint. -/
def orderedBranchEdgePath (T : OrderedBranchTarget) (s : OrderedBranchStep) :
    Fin (2*s.width+1) → (T.attach s).V :=
  Fin.cases (.inl (T.tip s.parent)) Sum.inr

/-- A physical edge path is embedded with exactly `2*width` edges.
This is an induced path, not merely a walk or an edge-count certificate. -/
def orderedBranchEdgeEmbedding (T : OrderedBranchTarget) (s : OrderedBranchStep) :
    SimpleGraph.pathGraph (2*s.width+1) ↪g (T.attach s).graph where
  toFun := orderedBranchEdgePath T s
  inj' := by
    intro x y h
    induction x using Fin.cases with
    | zero =>
      induction y using Fin.cases with
      | zero => rfl
      | succ y => simp [orderedBranchEdgePath] at h
    | succ x =>
      induction y using Fin.cases with
      | zero => simp [orderedBranchEdgePath] at h
      | succ y =>
        have hh : (Sum.inr x : T.V ⊕ Fin (2*s.width)) = Sum.inr y := h
        exact congrArg Fin.succ (Sum.inr.inj hh)
  map_rel_iff' := by
    intro x y
    change (T.attach s).graph.Adj (orderedBranchEdgePath T s x) (orderedBranchEdgePath T s y) ↔
      (SimpleGraph.pathGraph (2*s.width+1)).Adj x y
    induction x using Fin.cases with
    | zero =>
      induction y using Fin.cases with
      | zero => simp
      | succ y =>
        simp [orderedBranchEdgePath, OrderedBranchTarget.attach, SimpleGraph.pathGraph_adj,
          pathFirst, Fin.ext_iff]
    | succ x =>
      induction y using Fin.cases with
      | zero =>
        simp [orderedBranchEdgePath, OrderedBranchTarget.attach, SimpleGraph.pathGraph_adj,
          pathFirst, Fin.ext_iff]
      | succ y =>
        simp [orderedBranchEdgePath, OrderedBranchTarget.attach, SimpleGraph.pathGraph_adj]

@[simp] theorem orderedBranchEdgeEmbedding_first (T : OrderedBranchTarget) (s : OrderedBranchStep) :
    orderedBranchEdgeEmbedding T s 0 = .inl (T.tip s.parent) := rfl

theorem orderedBranchEdgeEmbedding_last (T : OrderedBranchTarget) (s : OrderedBranchStep) :
    orderedBranchEdgeEmbedding T s (Fin.last (2*s.width)) = (T.attach s).tip 0 := by
  have h : Fin.last (2*s.width) = (pathLast (show 0 < 2*s.width by have := s.positive; omega)).succ := by
    apply Fin.ext
    simp [pathLast]
    have := s.positive
    omega
  rw [h]
  rfl

theorem orderedBranch_attach_isTree (T : OrderedBranchTarget) (s : OrderedBranchStep)
    (hT : T.graph.IsTree) : (T.attach s).graph.IsTree :=
  bridgeGraph_isTree _ _ _ _ hT (pathGraph_isTree _ (by have := s.positive; omega))

theorem orderedBranch_grow_isTree (T : OrderedBranchTarget) (ss : List OrderedBranchStep)
    (hT : T.graph.IsTree) : (T.grow ss).graph.IsTree := by
  induction ss generalizing T with
  | nil => exact hT
  | cons s ss ih => exact ih (T.attach s) (orderedBranch_attach_isTree T s hT)

/-- The physical target is a tree independently of its width inequalities. -/
theorem orderedBranchTree_isTree (a : ℕ) (ha : 0<a)
    (right left : List OrderedBranchStep) : (orderedBranchTree a ha right left).graph.IsTree := by
  apply orderedBranch_grow_isTree
  apply orderedBranch_grow_isTree
  exact pathGraph_isTree _ (by omega)

end ExactPath
