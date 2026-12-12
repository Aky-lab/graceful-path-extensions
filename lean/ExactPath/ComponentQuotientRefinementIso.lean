import ExactPath.ComponentQuotientRefinementPaths

/-! # Identity-preserving composition of actual component quotients -/
namespace ExactPath.ComponentQuotient

universe u
variable {V : Type u} (G : SimpleGraph V) (F K : Set (Sym2 V))
  (hFK : F ⊆ K) (hG : G.IsAcyclic) (hK : K ⊆ G.edgeSet)

/-- The component obtained after contracting the minor quotient edges is the
same actual original coarse component. -/
def refinementComponentMap :
    Component (quotient G K) (coarseEdges G F K) → Component G F :=
  SimpleGraph.ConnectedComponent.lift (coarseMap G F K hFK)
    (fun _ _ w _ => coarseMap_eq_of_minor_walk G F K hFK hG hK w)

@[simp] theorem refinementComponentMap_mk (c : Component G K) :
    refinementComponentMap G F K hFK hG hK
      (componentOf (quotient G K) (coarseEdges G F K) c) = coarseMap G F K hFK c := rfl

 theorem refinementComponentMap_bijective :
    Function.Bijective (refinementComponentMap G F K hFK hG hK) := by
  constructor
  · apply SimpleGraph.ConnectedComponent.ind₂
    intro c d h
    change coarseMap G F K hFK c = coarseMap G F K hFK d at h
    exact SimpleGraph.ConnectedComponent.sound
      ((coarseMap_eq_iff_minor_reachable G F K hFK hG hK c d).mp h)
  · intro c
    induction c using SimpleGraph.ConnectedComponent.ind with
    | h v =>
      exact ⟨componentOf (quotient G K) (coarseEdges G F K) (componentOf G K v),rfl⟩

noncomputable def refinementComponentEquiv :
    Component (quotient G K) (coarseEdges G F K) ≃ Component G F :=
  Equiv.ofBijective (refinementComponentMap G F K hFK hG hK)
    (refinementComponentMap_bijective G F K hFK hG hK)

@[simp] theorem refinementComponentEquiv_mk (c : Component G K) :
    refinementComponentEquiv G F K hFK hG hK
      (componentOf (quotient G K) (coarseEdges G F K) c) = coarseMap G F K hFK c := rfl

/-- Every original vertex goes to its original coarse component. -/
@[simp] theorem refinementComponentEquiv_original (v : V) :
    refinementComponentEquiv G F K hFK hG hK
      (componentOf (quotient G K) (coarseEdges G F K) (componentOf G K v)) =
        componentOf G F v := rfl

 theorem refinement_original_edge (e : Sym2 V) :
    ((e.map (componentOf G K)).map
      (componentOf (quotient G K) (coarseEdges G F K))).map
      (refinementComponentEquiv G F K hFK hG hK) = e.map (componentOf G F) := by
  induction e using Sym2.inductionOn with
  | _ x y => rfl

/-- The retained major edges in the fine quotient still have exactly the
selected original edge identities. -/
noncomputable def coarseEdgesEquiv : F ≃ coarseEdges G F K :=
  Equiv.ofBijective (fun e => ⟨e.val.map (componentOf G K),⟨e.val,e.property,rfl⟩⟩)
    ⟨by
      intro e f h
      exact Subtype.ext (selected_edge_map_injective G K hG hK
        (hFK e.property) (hFK f.property) (congrArg Subtype.val h)), by
      rintro ⟨e,a,ha,rfl⟩
      exact ⟨⟨a,ha⟩,rfl⟩⟩

@[simp] theorem coarseEdgesEquiv_val (e : F) :
    (coarseEdgesEquiv G F K hFK hG hK e).val = e.val.map (componentOf G K) := rfl

variable [Finite V] (hT : G.IsTree)

/-- Cutting the major edges after passing to the fine quotient produces exactly
the coarse quotient, with its original component and edge identities. -/
noncomputable def refinementQuotientIso :
    quotient (quotient G K) (coarseEdges G F K) ≃g quotient G F where
  toEquiv := refinementComponentEquiv G F K hFK hT.isAcyclic hK
  map_rel_iff' := by
    intro c d
    change s(refinementComponentEquiv G F K hFK hT.isAcyclic hK c,
      refinementComponentEquiv G F K hFK hT.isAcyclic hK d) ∈ (quotient G F).edgeSet ↔
      s(c,d) ∈ (quotient (quotient G K) (coarseEdges G F K)).edgeSet
    rw [quotient_edgeSet G F hT.isAcyclic (hFK.trans hK),
      quotient_edgeSet (quotient G K) (coarseEdges G F K)
        (quotient_isTree G K hT hK).isAcyclic (coarseEdges_subset G F K hFK hT.isAcyclic hK)]
    constructor
    · rintro ⟨e,he,heq⟩
      refine ⟨e.map (componentOf G K),⟨e,he,rfl⟩, ?_⟩
      apply Sym2.map.injective (refinementComponentEquiv G F K hFK hT.isAcyclic hK).injective
      rw [refinement_original_edge]
      exact heq
    · rintro ⟨e,⟨a,ha,rfl⟩,heq⟩
      refine ⟨a,ha,?_⟩
      rw [← refinement_original_edge G F K hFK hT.isAcyclic hK a,heq]
      rfl

@[simp] theorem refinementQuotientIso_original (v : V) :
    refinementQuotientIso G F K hFK hK hT
      (componentOf (quotient G K) (coarseEdges G F K) (componentOf G K v)) =
        componentOf G F v := rfl

/-- The quotient-composition isomorphism preserves each named selected edge,
not merely its unordered endpoint count or the abstract tree shape. -/
theorem refinementQuotientIso_selected_edge (e : F) :
    (refinementQuotientIso G F K hFK hK hT).mapEdgeSet
      (selectedEdgeEquiv (quotient G K) (coarseEdges G F K)
        (quotient_isTree G K hT hK).isAcyclic
        (coarseEdges_subset G F K hFK hT.isAcyclic hK)
        (coarseEdgesEquiv G F K hFK hT.isAcyclic hK e)) =
    selectedEdgeEquiv G F hT.isAcyclic (hFK.trans hK) e := by
  apply Subtype.ext
  exact refinement_original_edge G F K hFK hT.isAcyclic hK e.val

end ExactPath.ComponentQuotient
