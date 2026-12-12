import ExactPath.ComponentQuotientBasic

/-! # Exact reassembly of an edge-cut tree from its components and bridge ports -/
namespace ExactPath.ComponentQuotient

universe u
variable {V : Type u} (G : SimpleGraph V) (F : Set (Sym2 V))
  (hG : G.IsAcyclic) (hF : F ⊆ G.edgeSet)

/-- Bridge ports are the endpoints of the corresponding original selected edge.
The noncomputable orientation changes neither vertices nor edge identities. -/
noncomputable def ports : QuotientPacket.Ports (quotient G F) (Fiber G F) where
  left e := (vertexEquiv G F).symm ((selectedEdgeEquiv G F hG hF).symm e).val.out.1
  right e := (vertexEquiv G F).symm ((selectedEdgeEquiv G F hG hF).symm e).val.out.2
  endpoints e := by
    change s(componentOf G F _, componentOf G F _) = e.val
    have hout : s(((selectedEdgeEquiv G F hG hF).symm e).val.out.1,
      ((selectedEdgeEquiv G F hG hF).symm e).val.out.2) =
      ((selectedEdgeEquiv G F hG hF).symm e).val :=
        ((selectedEdgeEquiv G F hG hF).symm e).val.out_eq
    rw [← Sym2.map_mk, hout]
    exact congrArg Subtype.val ((selectedEdgeEquiv G F hG hF).apply_symm_apply e)

 theorem ports_original_endpoints (e : (quotient G F).edgeSet) :
    (s((ports G F hG hF).left e, (ports G F hG hF).right e)).map
      (vertexEquiv G F) = ((selectedEdgeEquiv G F hG hF).symm e).val := by
  simp only [ports, Sym2.map_mk, Equiv.apply_symm_apply]
  exact ((selectedEdgeEquiv G F hG hF).symm e).val.out_eq

noncomputable abbrev assembly : SimpleGraph (Σ c : Component G F, Fiber G F c) :=
  QuotientPacket.graph (quotient G F) (Fiber G F) (componentGraph G F) (ports G F hG hF)

/-- Both internal packet edges and bridge edges retain their original identity. -/
noncomputable def originalEdge :
    QuotientPacket.Edge (quotient G F) (Fiber G F) (componentGraph G F) → G.edgeSet
  | .inl ⟨c,e⟩ => ⟨e.val.map Subtype.val, by
      rcases e with ⟨e,he⟩
      induction e using Sym2.inductionOn with
      | _ x y => exact he⟩
  | .inr e => ⟨((selectedEdgeEquiv G F hG hF).symm e).val,
      hF ((selectedEdgeEquiv G F hG hF).symm e).property⟩

 theorem endpoints_originalEdge
    (e : QuotientPacket.Edge (quotient G F) (Fiber G F) (componentGraph G F)) :
    (QuotientPacket.endpoints (quotient G F) (Fiber G F) (componentGraph G F)
      (ports G F hG hF) e).map (vertexEquiv G F) = (originalEdge G F hG hF e).val := by
  cases e with
  | inl e =>
    rcases e with ⟨c,e,he⟩
    induction e using Sym2.inductionOn with
    | _ x y => rfl
  | inr e => exact ports_original_endpoints G F hG hF e

 theorem originalEdge_surjective : Function.Surjective (originalEdge G F hG hF) := by
  rintro ⟨e,he⟩
  by_cases hs : e ∈ F
  · refine ⟨.inr (selectedEdgeEquiv G F hG hF ⟨e,hs⟩), ?_⟩
    apply Subtype.ext
    change (((selectedEdgeEquiv G F hG hF).symm
      (selectedEdgeEquiv G F hG hF ⟨e,hs⟩)).val) = e
    rw [Equiv.symm_apply_apply]
  · induction e using Sym2.inductionOn with
    | _ x y =>
      have hc : componentOf G F x = componentOf G F y :=
        SimpleGraph.ConnectedComponent.sound
          ((SimpleGraph.deleteEdges_adj.mpr ⟨he,hs⟩).reachable)
      let c := componentOf G F x
      let x' : Fiber G F c := ⟨x,rfl⟩
      let y' : Fiber G F c := ⟨y,hc.symm⟩
      exact ⟨.inl ⟨c,⟨s(x',y'),he⟩⟩,rfl⟩

 theorem originalEdge_injective : Function.Injective (originalEdge G F hG hF) := by
  intro e f hef
  apply QuotientPacket.endpoints_injective (quotient G F) (Fiber G F)
    (componentGraph G F) (ports G F hG hF)
  apply Sym2.map.injective (vertexEquiv G F).injective
  rw [endpoints_originalEdge, endpoints_originalEdge, hef]

noncomputable def originalEdgeEquiv :
    QuotientPacket.Edge (quotient G F) (Fiber G F) (componentGraph G F) ≃ G.edgeSet :=
  Equiv.ofBijective (originalEdge G F hG hF)
    ⟨originalEdge_injective G F hG hF, originalEdge_surjective G F hG hF⟩

/-- Reassembling all component-induced graphs at the actual original bridge
ports is isomorphic to the original graph, by forgetting component tags. -/
noncomputable def reassemblyIso : assembly G F hG hF ≃g G where
  toEquiv := vertexEquiv G F
  map_rel_iff' := by
    intro x y
    change s((vertexEquiv G F) x,(vertexEquiv G F) y) ∈ G.edgeSet ↔
      s(x,y) ∈ (assembly G F hG hF).edgeSet
    rw [QuotientPacket.graph_edgeSet]
    constructor
    · intro h
      obtain ⟨e,he⟩ := originalEdge_surjective G F hG hF
        ⟨s((vertexEquiv G F) x,(vertexEquiv G F) y),h⟩
      refine ⟨e, Sym2.map.injective (vertexEquiv G F).injective ?_⟩
      rw [endpoints_originalEdge]
      exact congrArg Subtype.val he
    · rintro ⟨e,he⟩
      have hh := congrArg (Sym2.map (vertexEquiv G F)) he
      rw [endpoints_originalEdge] at hh
      simp only [Sym2.map_mk] at hh
      exact hh ▸ (originalEdge G F hG hF e).property

@[simp] theorem reassemblyIso_apply (c : Component G F) (v : Fiber G F c) :
    reassemblyIso G F hG hF ⟨c,v⟩ = v.val := rfl

@[simp] theorem reassemblyIso_symm_apply (v : V) :
    (reassemblyIso G F hG hF).symm v = ⟨componentOf G F v,⟨v,rfl⟩⟩ := rfl

end ExactPath.ComponentQuotient
