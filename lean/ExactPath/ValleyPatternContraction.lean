import ExactPath.ComponentQuotientRefinementPaths

/-! # Guarded junctions in actual contractions
A junction whose incident edges all survive cannot merge with another vertex.
No quotient representation is an input.
-/
namespace ExactPath.ValleyPattern
open ComponentQuotient
universe u
variable {V : Type u} (G : SimpleGraph V) (K : Set (Sym2 V))

/-- Cutting all incident edges makes the actual component a singleton. -/
theorem component_eq_at_retained_vertex {v x : V}
    (keep : ∀ y, G.Adj v y → s(v,y) ∈ K)
    (h : componentOf G K x = componentOf G K v) : x = v := by
  by_contra hne
  obtain ⟨y,hy⟩ := (SimpleGraph.ConnectedComponent.exact h).nonempty_neighborSet_right hne
  change (G.deleteEdges K).Adj v y at hy
  rw [SimpleGraph.deleteEdges_adj] at hy
  exact hy.2 (keep y hy.1)

/-- Distinct fully guarded junctions stay distinct under contraction. -/
theorem retained_junctions_separate {v w : V}
    (keep : ∀ y, G.Adj v y → s(v,y) ∈ K) (hne : v ≠ w) :
    componentOf G K v ≠ componentOf G K w := by
  intro h
  exact hne (component_eq_at_retained_vertex G K keep h.symm).symm

/-- Quotient neighbors of a retained junction are exactly original neighbors. -/
theorem retained_junction_adj_iff (hG : G.IsAcyclic) (hK : K ⊆ G.edgeSet)
    {v : V} (keep : ∀ y, G.Adj v y → s(v,y) ∈ K) (c : Component G K) :
    (quotient G K).Adj (componentOf G K v) c ↔
      ∃ y, G.Adj v y ∧ componentOf G K y = c := by
  constructor
  · intro h
    obtain ⟨x,y,hxy,_,hx,hy⟩ :=
      (quotient_adj_iff_exists_original G K hG hK _ _).mp h
    have he := component_eq_at_retained_vertex G K keep hx
    subst x
    exact ⟨y,hxy,hy⟩
  · rintro ⟨y,hy,rfl⟩
    exact quotient_adj_of_selected G K hG hK (keep y hy)

/-- Distinct original neighbors cannot become parallel tree edges. -/
theorem retained_neighbor_injective (hG : G.IsAcyclic) (hK : K ⊆ G.edgeSet)
    {v : V} (keep : ∀ y, G.Adj v y → s(v,y) ∈ K) :
    Set.InjOn (componentOf G K) (G.neighborSet v) := by
  intro x hx y hy hxy
  have he := selected_edge_map_injective G K hG hK (keep x hx) (keep y hy)
    (show (s(v,x)).map (componentOf G K) = (s(v,y)).map (componentOf G K) by
      simp only [Sym2.map_mk,hxy])
  rcases Sym2.eq_iff.mp he with ⟨_,he⟩ | ⟨hv,hyv⟩
  · exact he
  · exact hyv.trans hv

/-- Actual neighbor sets are unchanged at a fully retained junction. -/
noncomputable def retainedNeighborEquiv (hG : G.IsAcyclic) (hK : K ⊆ G.edgeSet)
    {v : V} (keep : ∀ y, G.Adj v y → s(v,y) ∈ K) :
    G.neighborSet v ≃ (quotient G K).neighborSet (componentOf G K v) :=
  Equiv.ofBijective
    (fun y => ⟨componentOf G K y.val, quotient_adj_of_selected G K hG hK (keep y.val y.property)⟩)
    ⟨by
      intro x y h
      exact Subtype.ext (retained_neighbor_injective G K hG hK keep x.property y.property
        (congrArg Subtype.val h)), by
      intro c
      obtain ⟨y,hy,he⟩ := (retained_junction_adj_iff G K hG hK keep c.val).mp c.property
      exact ⟨⟨y,hy⟩,Subtype.ext he⟩⟩

theorem retained_neighbor_card (hG : G.IsAcyclic) (hK : K ⊆ G.edgeSet)
    {v : V} (keep : ∀ y, G.Adj v y → s(v,y) ∈ K) :
    Nat.card ((quotient G K).neighborSet (componentOf G K v)) =
      Nat.card (G.neighborSet v) :=
  (Nat.card_congr (retainedNeighborEquiv G K hG hK keep)).symm

/-- Both spine guards and the retained pendant retain every junction edge. -/
theorem keep_of_three_guards {v left right arm : V}
    (neighbors : ∀ y, G.Adj v y → y = left ∨ y = right ∨ y = arm)
    (hl : s(v,left) ∈ K) (hr : s(v,right) ∈ K) (ha : s(v,arm) ∈ K) :
    ∀ y, G.Adj v y → s(v,y) ∈ K := by
  intro y hy
  rcases neighbors y hy with rfl | rfl | rfl
  · exact hl
  · exact hr
  · exact ha

end ExactPath.ValleyPattern
