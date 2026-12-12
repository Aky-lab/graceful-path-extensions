import ExactPath.InternalEdgeInsertionOffsets
import ExactPath.EdgeSubdivisionGraph

namespace ExactPath.InternalEdgeInsertion
universe u
variable {V : Type u}

def spliceVertexEquiv (p : ℕ) : DoubleVertex V p ≃ V ⊕ Fin (2*p+2*p) :=
  (Equiv.sumAssoc V (Fin (2*p)) (Fin (2*p))).trans
    (Equiv.sumCongr (Equiv.refl V)
      ((Equiv.sumCongr (Equiv.refl _) Fin.revPerm).trans finSumFinEquiv))

@[simp] theorem spliceVertexEquiv_old (p : ℕ) (v : V) :
    spliceVertexEquiv p (oldVertex p v)=.inl v := rfl
@[simp] theorem spliceVertexEquiv_first (p : ℕ) (i : Fin (2*p)) :
    spliceVertexEquiv (V:=V) p (.inl (.inr i))=.inr (i.castAdd (2*p)) := rfl
@[simp] theorem spliceVertexEquiv_second (p : ℕ) (i : Fin (2*p)) :
    spliceVertexEquiv (V:=V) p (.inr i)=.inr (i.rev.natAdd (2*p)) := rfl

/-- The exchanged two-tail graph is precisely the old-edge subdivision, not
merely a graph with the same vertex and edge counts. Every old ID is fixed. -/
def spliceIso (G : SimpleGraph V) (x y : V) (p : ℕ) (hp : 0<2*p) :
    exchangedGraph G x y p hp ≃g subdivideEdge G x y (2*p+2*p) where
  toEquiv := spliceVertexEquiv p
  map_rel_iff' := by
    intro a b
    have hp0 : p≠0 := by omega
    rcases a with (a|a)|a <;> rcases b with (b|b)|b
    all_goals try have ha := a.isLt
    all_goals try have hb := b.isLt
    all_goals simp [spliceVertexEquiv,oldVertex,firstTip,secondTip,pendantTip,
      exchangedGraph,exchangeEdge,doubleTail,pendantGraph,subdivideEdge,edgeDeleted,
      SimpleGraph.edge_adj,SimpleGraph.pathGraph_adj,Sym2.eq_iff,Fin.ext_iff,
      pathLast,Fin.rev,hp0]
    all_goals first | omega | exact and_congr_right (fun _ => by omega)

@[simp] theorem spliceIso_old (G : SimpleGraph V) (x y : V) (p : ℕ) (hp : 0<2*p) (v : V) :
    spliceIso G x y p hp (oldVertex p v)=.inl v := rfl

end ExactPath.InternalEdgeInsertion
