import ExactPath.OrderedPatternMinorAncestry

/-! # The inherited component root is the nearest original vertex -/
namespace ExactPath.OrderedPattern
open ComponentQuotient
universe u
variable {V : Type u} [Finite V] (G : SimpleGraph V) (F : Set (Sym2 V))
  (c : Component G F) (hG : G.IsTree) (r : V)

/-- Every original walk from the old root into the minor component passes
through the constructed root. -/
theorem componentRoot_mem_walk {v : V} (hv : v ∈ c.supp) (w : G.Walk r v) :
    (componentRoot G F c hG r).val ∈ w.support := by
  have aux : ∀ {x y : V} (w : G.Walk x y), y ∈ c.supp →
      componentOf G (internalEdges G F c) x = componentOf G (internalEdges G F c) r →
      (componentRoot G F c hG r).val ∈ w.support := by
    intro x y w
    induction w with
    | @nil x =>
      intro hx he
      have hh : (⟨x,hx⟩ : Fiber G F c)=componentRoot G F c hG r :=
        (internalVertex_bijective G F c hG).injective
          (he.trans (componentRoot_eq G F c hG r).symm)
      have := congrArg Subtype.val hh
      simpa only [SimpleGraph.Walk.support_nil,List.mem_singleton] using this.symm
    | @cons x y z h w ih =>
      intro hz he
      by_cases hx : x ∈ c.supp
      · have hh : (⟨x,hx⟩ : Fiber G F c)=componentRoot G F c hG r :=
          (internalVertex_bijective G F c hG).injective
            (he.trans (componentRoot_eq G F c hG r).symm)
        have hh' := congrArg Subtype.val hh
        rw [← hh']
        exact (SimpleGraph.Walk.cons h w).start_mem_support
      · have hnot : s(x,y) ∉ internalEdges G F c := fun hs =>
          hx (internalEdges_endpoints G F c hs).1
        have hxy : componentOf G (internalEdges G F c) x =
            componentOf G (internalEdges G F c) y :=
          SimpleGraph.ConnectedComponent.sound
            ((SimpleGraph.deleteEdges_adj.mpr ⟨h,hnot⟩).reachable)
        exact w.support_subset_support_cons h (ih hz (hxy.symm.trans he))
  exact aux w hv rfl

/-- The constructed root minimizes actual original graph distance among all
vertices of the minor component. -/
theorem componentRoot_nearest (v : Fiber G F c) :
    G.dist r (componentRoot G F c hG r).val ≤ G.dist r v.val := by
  classical
  obtain ⟨w,hw⟩ := (hG.connected r v.val).exists_walk_length_eq_dist
  have hm := componentRoot_mem_walk G F c hG r v.property w
  have hd := G.dist_le (w.takeUntil (componentRoot G F c hG r).val hm)
  exact hd.trans ((SimpleGraph.Walk.length_takeUntil_le _ _).trans_eq hw)

/-- Every other component vertex is strictly farther from the old root. -/
theorem componentRoot_strictly_nearest (v : Fiber G F c)
    (hv : v ≠ componentRoot G F c hG r) :
    G.dist r (componentRoot G F c hG r).val < G.dist r v.val := by
  classical
  obtain ⟨w,hw⟩ := (hG.connected r v.val).exists_walk_length_eq_dist
  have hm := componentRoot_mem_walk G F c hG r v.property w
  have hn : (componentRoot G F c hG r).val ≠ v.val := by
    intro h
    exact hv (Subtype.ext h.symm)
  exact (G.dist_le (w.takeUntil _ hm)).trans_lt
    ((SimpleGraph.Walk.length_takeUntil_lt hm hn).trans_eq hw)

end ExactPath.OrderedPattern
