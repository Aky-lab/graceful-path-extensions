import ExactPath.ComponentQuotientGraph

/-! # The edge-cut component quotient is an actual tree -/
namespace ExactPath.ComponentQuotient

universe u
variable {V : Type u} (G : SimpleGraph V) (F : Set (Sym2 V))

 theorem quotient_adj_of_selected (hG : G.IsAcyclic) (hF : F ⊆ G.edgeSet)
    {x y : V} (he : s(x,y) ∈ F) :
    (quotient G F).Adj (componentOf G F x) (componentOf G F y) := by
  change s(componentOf G F x,componentOf G F y) ∈ (quotient G F).edgeSet
  rw [quotient_edgeSet G F hG hF]
  exact ⟨s(x,y),he,rfl⟩

 theorem quotient_reachable_of_adj (hG : G.IsAcyclic) (hF : F ⊆ G.edgeSet)
    {x y : V} (hxy : G.Adj x y) :
    (quotient G F).Reachable (componentOf G F x) (componentOf G F y) := by
  classical
  by_cases he : s(x,y) ∈ F
  · exact (quotient_adj_of_selected G F hG hF he).reachable
  · have hc := SimpleGraph.ConnectedComponent.sound
      ((SimpleGraph.deleteEdges_adj.mpr ⟨hxy,he⟩).reachable)
    change componentOf G F x = componentOf G F y at hc
    rw [hc]

 theorem quotient_reachable_of_walk (hG : G.IsAcyclic) (hF : F ⊆ G.edgeSet)
    {x y : V} (w : G.Walk x y) :
    (quotient G F).Reachable (componentOf G F x) (componentOf G F y) := by
  induction w with
  | nil => exact SimpleGraph.Reachable.refl _
  | cons h w ih => exact (quotient_reachable_of_adj G F hG hF h).trans ih

 theorem quotient_connected (hG : G.IsTree) (hF : F ⊆ G.edgeSet) :
    (quotient G F).Connected where
  preconnected := by
    apply SimpleGraph.ConnectedComponent.ind₂
    intro x y
    obtain ⟨w⟩ := hG.connected x y
    exact quotient_reachable_of_walk G F hG.isAcyclic hF w
  nonempty := hG.connected.nonempty.map (componentOf G F)

/-- The selected-edge quotient is a tree; both connectedness and acyclicity are
proved from the original tree, with no quotient hypotheses supplied. -/
theorem quotient_isTree [Finite V] (hG : G.IsTree) (hF : F ⊆ G.edgeSet) :
    (quotient G F).IsTree := by
  classical
  letI : Fintype V := Fintype.ofFinite V
  letI : Fintype (Component G F) := Fintype.ofFinite (Component G F)
  have he := Nat.card_congr (originalEdgeEquiv G F hG.isAcyclic hF)
  have hv := Nat.card_congr (vertexEquiv G F)
  have hc : ∀ c : Component G F,
      Nat.card (Fiber G F c) = Nat.card (componentGraph G F c).edgeSet + 1 := fun c =>
    (SimpleGraph.isTree_iff_connected_and_card.mp (componentGraph_isTree G F hG.isAcyclic c)).2.symm
  have ht := (SimpleGraph.isTree_iff_connected_and_card.mp hG).2
  rw [Nat.card_sum, Nat.card_sigma] at he
  rw [Nat.card_sigma] at hv
  simp_rw [hc] at hv
  rw [Finset.sum_add_distrib] at hv
  simp only [Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_one] at hv
  apply SimpleGraph.isTree_iff_connected_and_card.mpr
  refine ⟨quotient_connected G F hG hF, ?_⟩
  have hI : Nat.card (Component G F) = Fintype.card (Component G F) :=
    Nat.card_eq_fintype_card
  omega

 theorem quotient_card_edges (hG : G.IsAcyclic) (hF : F ⊆ G.edgeSet) :
    Nat.card (quotient G F).edgeSet = Nat.card F :=
  (Nat.card_congr (selectedEdgeEquiv G F hG hF)).symm

/-- Cutting exactly `|F|` actual edges creates exactly `|F| + 1` components. -/
theorem card_components [Finite V] (hG : G.IsTree) (hF : F ⊆ G.edgeSet) :
    Nat.card (Component G F) = Nat.card F + 1 := by
  have h := (SimpleGraph.isTree_iff_connected_and_card.mp (quotient_isTree G F hG hF)).2
  rw [quotient_card_edges G F hG.isAcyclic hF] at h
  exact h.symm

 theorem assembly_isTree [Finite V] (hG : G.IsTree) (hF : F ⊆ G.edgeSet) :
    (assembly G F hG.isAcyclic hF).IsTree :=
  (reassemblyIso G F hG.isAcyclic hF).isTree_iff.mpr hG

end ExactPath.ComponentQuotient
