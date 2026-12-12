import ExactPath.OrderedBranchGeometry
import ExactPath.EdgeSubdivisionGraph

namespace ExactPath

/-- The conventional leaf-subdivision vertex set retains the original leaf
as an old vertex and adds only internal vertices. The packet construction
instead includes that leaf as its last path vertex. -/
def orderedBranchLeafVertexEquiv (V : Type*) (k : ℕ) :
    ((V ⊕ Fin 1) ⊕ Fin k) ≃ (V ⊕ Fin (k+1)) where
  toFun := fun x => match x with
    | .inl (.inl v) => .inl v
    | .inl (.inr _) => .inr (Fin.last k)
    | .inr j => .inr j.castSucc
  invFun := fun x => match x with
    | .inl v => .inl (.inl v)
    | .inr j => Fin.lastCases (.inl (.inr 0)) (fun i => .inr i) j
  left_inv := by
    intro x
    cases x with
    | inl x => cases x with
      | inl v => rfl
      | inr v => simp; exact Subsingleton.elim _ _
    | inr j => simp
  right_inv := by
    intro x
    cases x with
    | inl v => rfl
    | inr j => induction j using Fin.lastCases <;> simp

/-- An actual leaf edge of a graph, before subdividing it. -/
def orderedBranchLeafGraph {V : Type*} (G : SimpleGraph V) (r : V) :
    SimpleGraph (V ⊕ Fin 1) := bridgeGraph G ⊥ r 0

/-- Packet attachment is isomorphic to conventional edge subdivision with
exactly `k` new internal vertices. In particular its original leaf endpoint
is preserved, rather than silently replaced by an unrelated graph vertex. -/
def orderedBranchLeafSubdivisionIso {V : Type*} (G : SimpleGraph V) (r : V) (k : ℕ) :
    subdivideEdge (orderedBranchLeafGraph G r) (.inl r) (.inr 0) k ≃g
      bridgeGraph G (SimpleGraph.pathGraph (k+1)) r (pathFirst (by omega)) where
  toEquiv := orderedBranchLeafVertexEquiv V k
  map_rel_iff' := by
    intro x y
    change (bridgeGraph G (SimpleGraph.pathGraph (k+1)) r (pathFirst (by omega))).Adj
      (orderedBranchLeafVertexEquiv V k x) (orderedBranchLeafVertexEquiv V k y) ↔ _
    cases x with
    | inl x =>
      cases x with
      | inl x =>
        cases y with
        | inl y => cases y with
          | inl y =>
            simp [orderedBranchLeafVertexEquiv, subdivideEdge, edgeDeleted,
              orderedBranchLeafGraph, SimpleGraph.deleteEdges_adj]
          | inr y =>
            have hy : y = 0 := Subsingleton.elim _ _
            subst y
            simp [orderedBranchLeafVertexEquiv, subdivideEdge, edgeDeleted,
              orderedBranchLeafGraph, SimpleGraph.deleteEdges_adj,
              pathFirst, Fin.ext_iff, and_comm]
        | inr y =>
          simp [orderedBranchLeafVertexEquiv, subdivideEdge, pathFirst, Fin.ext_iff, and_comm]
      | inr x =>
        have hx : x = 0 := Subsingleton.elim _ _
        subst x
        cases y with
        | inl y => cases y with
          | inl y =>
            simp [orderedBranchLeafVertexEquiv, subdivideEdge, edgeDeleted,
              orderedBranchLeafGraph, SimpleGraph.deleteEdges_adj,
              pathFirst, Fin.ext_iff, and_comm]
          | inr y =>
            have hy : y = 0 := Subsingleton.elim _ _
            subst y
            simp [orderedBranchLeafVertexEquiv, subdivideEdge, edgeDeleted,
              orderedBranchLeafGraph, SimpleGraph.deleteEdges_adj]
        | inr y =>
          simp [orderedBranchLeafVertexEquiv, subdivideEdge, SimpleGraph.pathGraph_adj]
          have := y.isLt
          omega
    | inr x =>
      cases y with
      | inl y => cases y with
        | inl y =>
          simp [orderedBranchLeafVertexEquiv, subdivideEdge, pathFirst, Fin.ext_iff, and_comm]
        | inr y =>
          have hy : y = 0 := Subsingleton.elim _ _
          subst y
          simp [orderedBranchLeafVertexEquiv, subdivideEdge, SimpleGraph.pathGraph_adj]
          have := x.isLt
          omega
      | inr y =>
        simp [orderedBranchLeafVertexEquiv, subdivideEdge, SimpleGraph.pathGraph_adj]

end ExactPath
