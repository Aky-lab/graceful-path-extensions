import ExactPath.ComponentQuotientTree

/-! # Refining an actual edge cut

For `F ⊆ K`, the `K`-components refine the `F`-components. The maps below keep
original vertices and selected-edge identities, and distinguish retained major
edges from minor edges absorbed within a coarser component.
-/
namespace ExactPath.ComponentQuotient

universe u
variable {V : Type u} (G : SimpleGraph V) (F K : Set (Sym2 V))

 theorem remainder_antitone (hFK : F ⊆ K) : remainder G K ≤ remainder G F := by
  intro x y hxy
  rw [SimpleGraph.deleteEdges_adj] at hxy ⊢
  exact ⟨hxy.1, fun h => hxy.2 (hFK h)⟩

/-- Forget the extra cuts, retaining each actual original component. -/
def coarseMap (hFK : F ⊆ K) : Component G K → Component G F :=
  SimpleGraph.ConnectedComponent.map (SimpleGraph.Hom.ofLE (remainder_antitone G F K hFK))

@[simp] theorem coarseMap_componentOf (hFK : F ⊆ K) (v : V) :
    coarseMap G F K hFK (componentOf G K v) = componentOf G F v := rfl

 theorem coarseMap_surjective (hFK : F ⊆ K) :
    Function.Surjective (coarseMap G F K hFK) :=
  SimpleGraph.ConnectedComponent.surjective_map_ofLE (remainder_antitone G F K hFK)

 theorem fiber_subset_coarse (hFK : F ⊆ K) (c : Component G K) :
    c.supp ⊆ (coarseMap G F K hFK c).supp := by
  intro v hv
  change componentOf G F v = coarseMap G F K hFK c
  change componentOf G K v = c at hv
  rw [← hv]
  rfl

/-- Original-vertex-preserving inclusion of a fine component into its coarse
component. In particular, an arbitrary port may be reused without changing it. -/
def fiberInclusion (hFK : F ⊆ K) (c : Component G K) :
    Fiber G K c ↪ Fiber G F (coarseMap G F K hFK c) where
  toFun v := ⟨v.val, fiber_subset_coarse G F K hFK c v.property⟩
  inj' := fun _ _ h => Subtype.ext
    (congrArg (fun z : Fiber G F (coarseMap G F K hFK c) => z.val) h)

@[simp] theorem fiberInclusion_val (hFK : F ⊆ K) (c : Component G K)
    (v : Fiber G K c) : (fiberInclusion G F K hFK c v).val = v.val := rfl

/-- The fine component is literally an induced subgraph of its coarse component. -/
def componentEmbedding (hFK : F ⊆ K) (c : Component G K) :
    componentGraph G K c ↪g componentGraph G F (coarseMap G F K hFK c) where
  toEmbedding := fiberInclusion G F K hFK c
  map_rel_iff' := Iff.rfl

 theorem selected_iff_components_ne (hG : G.IsAcyclic) {x y : V}
    (hxy : G.Adj x y) :
    s(x,y) ∈ F ↔ componentOf G F x ≠ componentOf G F y := by
  constructor
  · exact selected_components_ne G F hG hxy
  · intro hn
    by_contra he
    exact hn (SimpleGraph.ConnectedComponent.sound
      ((SimpleGraph.deleteEdges_adj.mpr ⟨hxy,he⟩).reachable))

/-- Minor connectors disappear under the coarser cut, precisely because both
original endpoints are in the same actual coarse component. -/
theorem coarseMap_eq_of_not_selected (hFK : F ⊆ K) {x y : V}
    (hxy : G.Adj x y) (he : s(x,y) ∉ F) :
    coarseMap G F K hFK (componentOf G K x) =
      coarseMap G F K hFK (componentOf G K y) :=
  SimpleGraph.ConnectedComponent.sound
    ((SimpleGraph.deleteEdges_adj.mpr ⟨hxy,he⟩).reachable)

/-- The unordered original identity commutes with passing to a coarser cut. -/
theorem selected_edge_coarseMap (hFK : F ⊆ K) (hG : G.IsAcyclic)
    (hK : K ⊆ G.edgeSet) (e : F) :
    ((selectedEdgeEquiv G K hG hK ⟨e.val,hFK e.property⟩).val).map
        (coarseMap G F K hFK) =
      (selectedEdgeEquiv G F hG (hFK.trans hK) e).val := by
  simp only [selectedEdgeEquiv_val, Sym2.map_map]
  rfl

/-- Composition of cut refinements is exact, rather than only isomorphic. -/
theorem coarseMap_comp {L : Set (Sym2 V)} (hFK : F ⊆ K) (hKL : K ⊆ L)
    (c : Component G L) :
    coarseMap G F K hFK (coarseMap G K L hKL c) =
      coarseMap G F L (hFK.trans hKL) c := by
  induction c using SimpleGraph.ConnectedComponent.ind with
  | h v => rfl

end ExactPath.ComponentQuotient
