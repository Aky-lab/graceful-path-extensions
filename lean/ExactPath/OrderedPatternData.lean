import ExactPath.OrderedPatternPacketAncestry

/-! # Hereditary actual rooted side-order data for the arbitrary-host theorem -/
namespace ExactPath.OrderedPattern
open ComponentQuotient
universe u v
variable {V : Type u} {W : Type v}

/-- The source theorem's finite combinatorial choices, on actual graph edges.
No labeling or ancestry invariance is assumed. Ancestry is edge separation. -/
structure Data (G : SimpleGraph V) where
  root : V
  side : G.edgeSet → Bool
  sides : RootSides G root side
  rank : G.edgeSet → ℕ
  rank_injective : Function.Injective rank
  ancestor_before : ∀ e f : G.edgeSet,
    StrictAncestor G root e.val f.val → rank e < rank f

namespace Data
variable {G : SimpleGraph V} (D : Data G)

/-- Actual surviving edges retain both side names and positions in the order. -/
noncomputable def contract (K : Set (Sym2 V)) (hG : G.IsAcyclic)
    (hK : K ⊆ G.edgeSet) : Data (quotient G K) where
  root := componentOf G K D.root
  side := quotientSide G K hG hK D.side
  sides := quotient_rootSides G K hG hK D.root D.side D.sides
  rank e := D.rank ⟨((selectedEdgeEquiv G K hG hK).symm e).val,
    hK ((selectedEdgeEquiv G K hG hK).symm e).property⟩
  rank_injective := by
    intro e f h
    have he := congrArg Subtype.val (D.rank_injective h)
    exact (selectedEdgeEquiv G K hG hK).symm.injective (Subtype.ext he)
  ancestor_before := by
    intro e f h
    apply D.ancestor_before
    apply (contraction_strictAncestor_iff G K hG hK D.root
      ((selectedEdgeEquiv G K hG hK).symm e).property
      ((selectedEdgeEquiv G K hG hK).symm f).property).mp
    have he := congrArg Subtype.val ((selectedEdgeEquiv G K hG hK).apply_symm_apply e)
    have hf := congrArg Subtype.val ((selectedEdgeEquiv G K hG hK).apply_symm_apply f)
    rw [selectedEdgeEquiv_val] at he hf
    rw [he,hf]
    exact h

/-- The induced actual minor component inherits its unique nearest root and
literal original edge order. -/
noncomputable def component [Finite V] (F : Set (Sym2 V)) (c : Component G F)
    (hG : G.IsTree) : Data (componentGraph G F c) where
  root := componentRoot G F c hG D.root
  side := componentSide G F c D.side
  sides := component_rootSides G F c hG D.root D.side D.sides
  rank e := D.rank ⟨e.val.map Subtype.val,
    internalEdges_subset G F c ⟨e.val,e.property,rfl⟩⟩
  rank_injective := by
    intro e f h
    apply Subtype.ext
    exact Sym2.map.injective Subtype.val_injective (congrArg Subtype.val (D.rank_injective h))
  ancestor_before := by
    intro e f h
    exact D.ancestor_before _ _ ((component_strictAncestor_iff G F c hG D.root e f).mp h)

/-- Outside the old-root component the inherited datum uses a single side. -/
theorem component_side_constant [Finite V] (F : Set (Sym2 V)) (c : Component G F)
    (hG : G.IsTree) (hr : D.root ∉ c.supp)
    (e f : (componentGraph G F c).edgeSet) :
    (D.component F c hG).side e = (D.component F c hG).side f :=
  component_single_side G F c hG.isAcyclic D.root hr D.side D.sides e f

end Data
end ExactPath.OrderedPattern
