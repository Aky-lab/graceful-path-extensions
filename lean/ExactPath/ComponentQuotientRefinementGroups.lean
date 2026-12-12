import ExactPath.ComponentQuotientRefinementIso

/-! # The actual groups of fine components inside each coarse component -/
namespace ExactPath.ComponentQuotient

universe u
variable {V : Type u} (G : SimpleGraph V) (F K : Set (Sym2 V)) (hFK : F ⊆ K)

abbrev CoarseFiber (c : Component G F) :=
  {d : Component G K // coarseMap G F K hFK d = c}

/-- The fine quotient induced on the fine components belonging to one original
coarse component. -/
def coarseGroupGraph (c : Component G F) : SimpleGraph (CoarseFiber G F K hFK c) :=
  (quotient G K).induce {d | coarseMap G F K hFK d = c}

/-- Partition a coarse original component into its actual fine components.
The equivalence is literally the identity on underlying original vertices. -/
def coarseVertexEquiv (c : Component G F) :
    (Σ d : CoarseFiber G F K hFK c, Fiber G K d.val) ≃ Fiber G F c where
  toFun x := ⟨x.2.val, by
    change componentOf G F x.2.val = c
    exact (congrArg (coarseMap G F K hFK) x.2.property).trans x.1.property⟩
  invFun v := ⟨⟨componentOf G K v.val,v.property⟩,⟨v.val,rfl⟩⟩
  left_inv := by
    rintro ⟨⟨d,hd⟩,v,hv⟩
    change componentOf G K v = d at hv
    subst d
    rfl
  right_inv _ := rfl

@[simp] theorem coarseVertexEquiv_val (c : Component G F)
    (x : Σ d : CoarseFiber G F K hFK c, Fiber G K d.val) :
    (coarseVertexEquiv G F K hFK c x).val = x.2.val := rfl

@[simp] theorem coarseVertexEquiv_symm_val (c : Component G F) (v : Fiber G F c) :
    ((coarseVertexEquiv G F K hFK c).symm v).2.val = v.val := rfl

variable (hG : G.IsAcyclic) (hK : K ⊆ G.edgeSet)

/-- Each induced fine group is exactly a component of the minor-edge remainder,
with no choice or change of its fine-component vertices. -/
noncomputable def coarseFiberEquiv (c : Component G F) :
    Fiber (quotient G K) (coarseEdges G F K)
      ((refinementComponentEquiv G F K hFK hG hK).symm c) ≃ CoarseFiber G F K hFK c where
  toFun d := ⟨d.val, by
    have h := congrArg (refinementComponentEquiv G F K hFK hG hK) d.property
    simpa only [refinementComponentEquiv_mk, Equiv.apply_symm_apply] using h⟩
  invFun d := ⟨d.val, by
    apply (refinementComponentEquiv G F K hFK hG hK).injective
    simpa only [refinementComponentEquiv_mk, Equiv.apply_symm_apply] using d.property⟩
  left_inv _ := rfl
  right_inv _ := rfl

noncomputable def coarseGroupIso (c : Component G F) :
    componentGraph (quotient G K) (coarseEdges G F K)
      ((refinementComponentEquiv G F K hFK hG hK).symm c) ≃g
        coarseGroupGraph G F K hFK c where
  toEquiv := coarseFiberEquiv G F K hFK hG hK c
  map_rel_iff' := Iff.rfl

@[simp] theorem coarseGroupIso_val (c : Component G F)
    (d : Fiber (quotient G K) (coarseEdges G F K)
      ((refinementComponentEquiv G F K hFK hG hK).symm c)) :
    (coarseGroupIso G F K hFK hG hK c d).val = d.val := rfl

/-- Every group of minor connectors is an actual induced subtree of the fine
quotient. This conclusion is derived for arbitrary cut sets. -/
theorem coarseGroupGraph_isTree [Finite V] (hT : G.IsTree) (hK : K ⊆ G.edgeSet)
    (c : Component G F) :
    (coarseGroupGraph G F K hFK c).IsTree :=
  (coarseGroupIso G F K hFK hT.isAcyclic hK c).isTree_iff.mp
    (componentGraph_isTree (quotient G K) (coarseEdges G F K)
      (quotient_isTree G K hT hK).isAcyclic _)

/-- Orders of coarse components are exact sums of orders of their fine pieces. -/
theorem card_coarse_component [Finite V] (c : Component G F)
    [Fintype (CoarseFiber G F K hFK c)] :
    Nat.card (Fiber G F c) =
      ∑ d : CoarseFiber G F K hFK c, Nat.card (Fiber G K d.val) := by
  classical
  have h := Nat.card_congr (coarseVertexEquiv G F K hFK c)
  rw [Nat.card_sigma] at h
  exact h.symm

end ExactPath.ComponentQuotient
