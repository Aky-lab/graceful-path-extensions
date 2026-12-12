import ExactPath.ComponentQuotientRefinement

/-! # Actual paths under a refined edge cut -/
namespace ExactPath.ComponentQuotient

universe u
variable {V : Type u} (G : SimpleGraph V) (F K : Set (Sym2 V))

/-- The major selected edges, with their actual endpoints in the fine quotient. -/
def coarseEdges : Set (Sym2 (Component G K)) := Sym2.map (componentOf G K) '' F

 theorem coarseEdges_subset (hFK : F ⊆ K) (hG : G.IsAcyclic) (hK : K ⊆ G.edgeSet) :
    coarseEdges G F K ⊆ (quotient G K).edgeSet := by
  rw [quotient_edgeSet G K hG hK]
  exact Set.image_mono hFK

 theorem quotient_adj_iff_exists_original (hG : G.IsAcyclic) (hK : K ⊆ G.edgeSet)
    (c d : Component G K) :
    (quotient G K).Adj c d ↔ ∃ x y : V, G.Adj x y ∧ s(x,y) ∈ K ∧
      componentOf G K x = c ∧ componentOf G K y = d := by
  change s(c,d) ∈ (quotient G K).edgeSet ↔ _
  rw [quotient_edgeSet G K hG hK]
  constructor
  · rintro ⟨e,he,hcd⟩
    induction e using Sym2.inductionOn with
    | _ x y =>
      simp only [Sym2.map_mk, Sym2.eq_iff] at hcd
      rcases hcd with ⟨hx,hy⟩ | ⟨hx,hy⟩
      · exact ⟨x,y,hK he,he,hx,hy⟩
      · exact ⟨y,x,(hK he).symm,by simpa only [Sym2.eq_swap] using he,hy,hx⟩
  · rintro ⟨x,y,hxy,he,hx,hy⟩
    exact ⟨s(x,y),he,by simp only [Sym2.map_mk,hx,hy]⟩

 theorem minor_adj_of_original (hFK : F ⊆ K) (hG : G.IsAcyclic)
    (hK : K ⊆ G.edgeSet) {x y : V} (he : s(x,y) ∈ K) (hn : s(x,y) ∉ F) :
    ((quotient G K).deleteEdges (coarseEdges G F K)).Adj
      (componentOf G K x) (componentOf G K y) := by
  rw [SimpleGraph.deleteEdges_adj]
  refine ⟨quotient_adj_of_selected G K hG hK he, ?_⟩
  rintro ⟨e,heF,heq⟩
  have hh : e = s(x,y) := selected_edge_map_injective G K hG hK
    (hFK heF) he heq
  exact hn (hh ▸ heF)

 theorem minor_reachable_of_remainder_adj (hFK : F ⊆ K) (hG : G.IsAcyclic)
    (hK : K ⊆ G.edgeSet) {x y : V} (hxy : (remainder G F).Adj x y) :
    ((quotient G K).deleteEdges (coarseEdges G F K)).Reachable
      (componentOf G K x) (componentOf G K y) := by
  classical
  rw [SimpleGraph.deleteEdges_adj] at hxy
  by_cases he : s(x,y) ∈ K
  · exact (minor_adj_of_original G F K hFK hG hK he hxy.2).reachable
  · have hc : componentOf G K x = componentOf G K y :=
      SimpleGraph.ConnectedComponent.sound
        ((SimpleGraph.deleteEdges_adj.mpr ⟨hxy.1,he⟩).reachable)
    rw [hc]

 theorem minor_reachable_of_remainder_walk (hFK : F ⊆ K) (hG : G.IsAcyclic)
    (hK : K ⊆ G.edgeSet) {x y : V} (w : (remainder G F).Walk x y) :
    ((quotient G K).deleteEdges (coarseEdges G F K)).Reachable
      (componentOf G K x) (componentOf G K y) := by
  induction w with
  | nil => exact SimpleGraph.Reachable.refl _
  | cons h w ih => exact (minor_reachable_of_remainder_adj G F K hFK hG hK h).trans ih

 theorem coarseMap_eq_of_minor_adj (hFK : F ⊆ K) (hG : G.IsAcyclic)
    (hK : K ⊆ G.edgeSet) {c d : Component G K}
    (hcd : ((quotient G K).deleteEdges (coarseEdges G F K)).Adj c d) :
    coarseMap G F K hFK c = coarseMap G F K hFK d := by
  rw [SimpleGraph.deleteEdges_adj] at hcd
  obtain ⟨x,y,hxy,he,hx,hy⟩ := (quotient_adj_iff_exists_original G K hG hK c d).mp hcd.1
  subst c; subst d
  apply coarseMap_eq_of_not_selected G F K hFK hxy
  intro heF
  exact hcd.2 ⟨s(x,y),heF,rfl⟩

 theorem coarseMap_eq_of_minor_walk (hFK : F ⊆ K) (hG : G.IsAcyclic)
    (hK : K ⊆ G.edgeSet) {c d : Component G K}
    (w : ((quotient G K).deleteEdges (coarseEdges G F K)).Walk c d) :
    coarseMap G F K hFK c = coarseMap G F K hFK d := by
  induction w with
  | nil => rfl
  | cons h w ih => exact (coarseMap_eq_of_minor_adj G F K hFK hG hK h).trans ih

/-- Fine components are connected by minor quotient edges if and only if they
belong to the same actual coarse component. This is the multiscale grouping
criterion, proved from paths in the original tree. -/
theorem coarseMap_eq_iff_minor_reachable (hFK : F ⊆ K) (hG : G.IsAcyclic)
    (hK : K ⊆ G.edgeSet) (c d : Component G K) :
    coarseMap G F K hFK c = coarseMap G F K hFK d ↔
      ((quotient G K).deleteEdges (coarseEdges G F K)).Reachable c d := by
  constructor
  · induction c,d using SimpleGraph.ConnectedComponent.ind₂ with
    | h x y =>
      intro h
      obtain ⟨w⟩ := SimpleGraph.ConnectedComponent.exact h
      exact minor_reachable_of_remainder_walk G F K hFK hG hK w
  · rintro ⟨w⟩
    exact coarseMap_eq_of_minor_walk G F K hFK hG hK w

end ExactPath.ComponentQuotient
