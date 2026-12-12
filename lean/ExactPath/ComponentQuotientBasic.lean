import ExactPath.QuotientPacketGraph

/-!
# The actual components obtained by cutting selected edges of a tree

The selected set consists of unordered original edges. Components are Mathlib's
connected components of the edge-deleted graph; no decomposition is assumed.
-/
namespace ExactPath.ComponentQuotient

universe u
variable {V : Type u} (G : SimpleGraph V) (F : Set (Sym2 V))

abbrev remainder : SimpleGraph V := G.deleteEdges F
abbrev Component := (remainder G F).ConnectedComponent
abbrev componentOf (v : V) : Component G F := (remainder G F).connectedComponentMk v
abbrev Fiber (c : Component G F) := {v : V // v ∈ c.supp}

/-- The graph induced by the original graph on an actual remaining component. -/
def componentGraph (c : Component G F) : SimpleGraph (Fiber G F c) := G.induce c.supp

/-- Forget the component tag without changing any original vertex. -/
def vertexEquiv : (Σ c : Component G F, Fiber G F c) ≃ V where
  toFun x := x.2.val
  invFun v := ⟨componentOf G F v, ⟨v, rfl⟩⟩
  left_inv := by
    rintro ⟨c, v, hv⟩
    change componentOf G F v = c at hv
    subst c
    rfl
  right_inv _ := rfl

@[simp] theorem vertexEquiv_apply (c : Component G F) (v : Fiber G F c) :
    vertexEquiv G F ⟨c,v⟩ = v.val := rfl

@[simp] theorem vertexEquiv_symm_apply (v : V) :
    (vertexEquiv G F).symm v = ⟨componentOf G F v, ⟨v,rfl⟩⟩ := rfl

 theorem remainder_le_delete_singleton {e : Sym2 V} (he : e ∈ F) :
    remainder G F ≤ G.deleteEdges {e} := by
  intro x y hxy
  rw [SimpleGraph.deleteEdges_adj] at hxy ⊢
  refine ⟨hxy.1, ?_⟩
  intro h
  exact hxy.2 ((Set.mem_singleton_iff.mp h) ▸ he)

/-- A selected tree edge always joins two different remaining components. -/
theorem selected_components_ne (hG : G.IsAcyclic) {x y : V}
    (hxy : G.Adj x y) (hF : s(x,y) ∈ F) :
    componentOf G F x ≠ componentOf G F y := by
  intro h
  have hb := (SimpleGraph.isAcyclic_iff_forall_adj_isBridge.mp hG hxy).2
  exact hb ((SimpleGraph.ConnectedComponent.exact h).mono
    (remainder_le_delete_singleton G F hF))

/-- Inside one remaining component, an original edge was not selected. -/
theorem not_selected_of_same_component (hG : G.IsAcyclic) {x y : V}
    (hxy : G.Adj x y) (hc : componentOf G F x = componentOf G F y) :
    s(x,y) ∉ F := fun h => selected_components_ne G F hG hxy h hc

 theorem componentGraph_eq_remainder (hG : G.IsAcyclic) (c : Component G F) :
    componentGraph G F c = c.toSimpleGraph := by
  ext x y
  change G.Adj x.val y.val ↔ (G.deleteEdges F).Adj x.val y.val
  rw [SimpleGraph.deleteEdges_adj]
  constructor
  · intro h
    exact ⟨h, not_selected_of_same_component G F hG h (x.property.trans y.property.symm)⟩
  · exact And.left

 theorem componentGraph_isTree (hG : G.IsAcyclic) (c : Component G F) :
    (componentGraph G F c).IsTree := by
  rw [componentGraph_eq_remainder G F hG]
  exact (hG.anti (G.deleteEdges_le F)).isTree_connectedComponent c

/-- The original selected edge can be recovered from its component endpoints.
Two distinct surviving bridges cannot become parallel edges. -/
theorem selected_edge_map_injective (hG : G.IsAcyclic) (hF : F ⊆ G.edgeSet) :
    Set.InjOn (Sym2.map (componentOf G F)) F := by
  intro e he f hf hef
  induction e using Sym2.inductionOn with
  | _ x y =>
    induction f using Sym2.inductionOn with
    | _ z t =>
      by_contra hne
      have hb := (SimpleGraph.isAcyclic_iff_forall_adj_isBridge.mp hG (hF he)).2
      have hzt : (G.deleteEdges {s(x,y)}).Adj z t := by
        rw [SimpleGraph.deleteEdges_adj]
        exact ⟨hF hf, by simpa only [Set.mem_singleton_iff] using Ne.symm hne⟩
      have hh : ∀ {a b : V}, componentOf G F a = componentOf G F b →
          (G.deleteEdges {s(x,y)}).Reachable a b := fun h =>
        (SimpleGraph.ConnectedComponent.exact h).mono
          (remainder_le_delete_singleton G F he)
      simp only [Sym2.map_mk, Sym2.eq_iff] at hef
      rcases hef with ⟨hx,hy⟩ | ⟨hx,hy⟩
      · exact hb ((hh hx).trans (hzt.reachable.trans (hh hy.symm)))
      · exact hb ((hh hx).trans (hzt.symm.reachable.trans (hh hy.symm)))

/-- The quotient uses exactly the images of the selected original edges. -/
def quotient : SimpleGraph (Component G F) :=
  SimpleGraph.fromEdgeSet (Sym2.map (componentOf G F) '' F)

 theorem quotient_edgeSet (hG : G.IsAcyclic) (hF : F ⊆ G.edgeSet) :
    (quotient G F).edgeSet = Sym2.map (componentOf G F) '' F := by
  rw [quotient, SimpleGraph.edgeSet_fromEdgeSet]
  ext e
  constructor
  · exact And.left
  · rintro ⟨a,ha,rfl⟩
    refine ⟨⟨a,ha,rfl⟩, ?_⟩
    induction a using Sym2.inductionOn with
    | _ x y =>
      simpa only [Sym2.map_mk, Sym2.mk_isDiag_iff] using
        selected_components_ne G F hG (hF ha) ha

/-- An identity-preserving bijection from the selected original edges to the
actual edge set of the quotient. -/
noncomputable def selectedEdgeEquiv (hG : G.IsAcyclic) (hF : F ⊆ G.edgeSet) :
    F ≃ (quotient G F).edgeSet :=
  Equiv.ofBijective (fun e => ⟨e.val.map (componentOf G F), by
    rw [quotient_edgeSet G F hG hF]
    exact ⟨e.val,e.property,rfl⟩⟩) ⟨by
      intro e f h
      exact Subtype.ext (selected_edge_map_injective G F hG hF e.property f.property
        (congrArg Subtype.val h)), by
      rintro ⟨e,he⟩
      rw [quotient_edgeSet G F hG hF] at he
      obtain ⟨a,ha,rfl⟩ := he
      exact ⟨⟨a,ha⟩,rfl⟩⟩

@[simp] theorem selectedEdgeEquiv_val (hG : G.IsAcyclic) (hF : F ⊆ G.edgeSet) (e : F) :
    (selectedEdgeEquiv G F hG hF e).val = e.val.map (componentOf G F) := rfl

end ExactPath.ComponentQuotient
