import ExactPath.OrderedSchedulingIndexedTarget
import Mathlib.Data.Sym.Sym2.Order

/-! # Constant-operation incoming-edge inversion with cached parents
Edges are represented by their sorted endpoint pair. Sorting this pair,
reading its first endpoint's parent, comparing it to the second endpoint,
and selecting an endpoint are the four unit operations in this model.
-/
namespace ExactPath.OrderedPattern.Scheduling
variable {n : ℕ} {G : SimpleGraph (Fin n)} {r : Fin n}
  (E : RootedEdgeEncoding G r)

def fastChild (e : G.edgeSet) : {v : Fin n // v ≠ r} := by
  let p := Sym2.sortEquiv e.val
  have he : s(p.val.1,p.val.2) = e.val := Sym2.sortEquiv.symm_apply_apply e.val
  have ha : G.Adj p.val.1 p.val.2 := by rw [← SimpleGraph.mem_edgeSet, he]; exact e.property
  exact if h : E.parent p.val.1 = p.val.2 then
    ⟨p.val.1, by
      intro hr
      have hp : E.parent p.val.1 = r := (congrArg E.parent hr).trans E.parent_root
      exact ha.ne (hr.trans (hp.symm.trans h))⟩
    else ⟨p.val.2, by
      rcases (E.adj_iff _ _).mp ha with ⟨_,hp⟩ | ⟨hv,_⟩
      · exact (h hp).elim
      · exact hv⟩

 theorem edge_fastChild (e : G.edgeSet) : E.edge (fastChild E e) = e := by
  unfold fastChild
  dsimp only
  split_ifs with h
  · apply Subtype.ext
    change s(E.parent (Sym2.sortEquiv e.val).val.1,(Sym2.sortEquiv e.val).val.1) = e.val
    rw [h,Sym2.eq_swap]
    exact Sym2.sortEquiv.symm_apply_apply e.val
  · apply Subtype.ext
    have he : s((Sym2.sortEquiv e.val).val.1,(Sym2.sortEquiv e.val).val.2) = e.val :=
      Sym2.sortEquiv.symm_apply_apply e.val
    have ha : G.Adj (Sym2.sortEquiv e.val).val.1 (Sym2.sortEquiv e.val).val.2 := by
      rw [← SimpleGraph.mem_edgeSet, he]; exact e.property
    rcases (E.adj_iff _ _).mp ha with ⟨_,hp⟩ | ⟨_,hp⟩
    · exact (h hp).elim
    · change s(E.parent (Sym2.sortEquiv e.val).val.2,(Sym2.sortEquiv e.val).val.2) = e.val
      rw [hp]; exact he

 theorem fastChild_eq (e : G.edgeSet) : fastChild E e = child E e := by
  apply E.edge_injective
  rw [edge_fastChild,child_edge]

/-- The fixed four-operation interpretation assumes the parent function is a
materialized table, as supplied by the preprocessing evaluator. -/
def fastChildCounted (e : G.edgeSet) : {v : Fin n // v ≠ r} × ℕ :=
  (fastChild E e, 1+1+1+1)

 theorem fastChildCounted_cost (e : G.edgeSet) : (fastChildCounted E e).2 = 4 := rfl

end ExactPath.OrderedPattern.Scheduling
