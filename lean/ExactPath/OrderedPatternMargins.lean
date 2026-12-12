import ExactPath.OrderedPatternTransport

/-! # Relative margin predicates on hereditary actual pattern data -/
namespace ExactPath.OrderedPattern
open ComponentQuotient
open scoped BigOperators
attribute [local instance] Classical.propDecidable
universe u
namespace Data
variable {V : Type u} {G : SimpleGraph V} (D : Data G)

/-- The source's exact earlier, same-side, nonancestor set. -/
noncomputable def earlier [Fintype G.edgeSet] (e : G.edgeSet) : Finset G.edgeSet :=
  Finset.univ.filter (fun f => D.side f=D.side e ∧ D.rank f<D.rank e ∧
    ¬ StrictAncestor G D.root f.val e.val)

def RelativeMargin [Fintype G.edgeSet] (eta : ℝ) (L : G.edgeSet → ℝ) : Prop :=
  ∀e,(1+eta)*(∑f∈D.earlier e,L f)≤L e

/-- Original identity of an edge in the contracted pattern. -/
noncomputable def retainedEdge (K : Set (Sym2 V)) (hG : G.IsAcyclic)
    (hK : K ⊆ G.edgeSet) (e : (quotient G K).edgeSet) : G.edgeSet :=
  ⟨((selectedEdgeEquiv G K hG hK).symm e).val,
    hK ((selectedEdgeEquiv G K hG hK).symm e).property⟩

 theorem retainedEdge_injective (K : Set (Sym2 V)) (hG : G.IsAcyclic)
    (hK : K ⊆ G.edgeSet) : Function.Injective (retainedEdge K hG hK) := by
  intro e f h
  apply (selectedEdgeEquiv G K hG hK).symm.injective
  exact Subtype.ext (congrArg (fun z : G.edgeSet => z.val) h)

 theorem contract_ancestor_iff (K : Set (Sym2 V)) (hG : G.IsAcyclic)
    (hK : K ⊆ G.edgeSet) (e f : (quotient G K).edgeSet) :
    StrictAncestor (quotient G K) (D.contract K hG hK).root e.val f.val ↔
      StrictAncestor G D.root (retainedEdge K hG hK e).val (retainedEdge K hG hK f).val := by
  have hi := contraction_strictAncestor_iff G K hG hK D.root
    ((selectedEdgeEquiv G K hG hK).symm e).property
    ((selectedEdgeEquiv G K hG hK).symm f).property
  have he := congrArg Subtype.val ((selectedEdgeEquiv G K hG hK).apply_symm_apply e)
  have hf := congrArg Subtype.val ((selectedEdgeEquiv G K hG hK).apply_symm_apply f)
  rw [selectedEdgeEquiv_val] at he hf
  rw [he,hf] at hi
  exact hi

 theorem contract_earlier_subset [Fintype G.edgeSet] (K : Set (Sym2 V))
    (hG : G.IsAcyclic) (hK : K ⊆ G.edgeSet) [Fintype (quotient G K).edgeSet]
    (e : (quotient G K).edgeSet) :
    ((D.contract K hG hK).earlier e).image (retainedEdge K hG hK) ⊆
      D.earlier (retainedEdge K hG hK e) := by
  classical
  intro a ha
  obtain ⟨f,hf,rfl⟩ := Finset.mem_image.mp ha
  obtain ⟨_,hs,hr,hn⟩ := Finset.mem_filter.mp hf
  refine Finset.mem_filter.mpr ⟨Finset.mem_univ _,hs,hr,?_⟩
  exact (not_congr (D.contract_ancestor_iff K hG hK f e)).mp hn

/-- Relative margins survive the constructed contraction data without any
hypothesis supplying the inherited earlier set or ancestor relation. -/
theorem contract_relativeMargin [Fintype G.edgeSet] (K : Set (Sym2 V))
    (hG : G.IsAcyclic) (hK : K ⊆ G.edgeSet) [Fintype (quotient G K).edgeSet]
    (eta : ℝ) (heta : 0≤1+eta) (L : G.edgeSet → ℝ) (hL : ∀e,0≤L e)
    (hmargin : D.RelativeMargin eta L) :
    (D.contract K hG hK).RelativeMargin eta (fun e => L (retainedEdge K hG hK e)) := by
  classical
  intro e
  apply le_trans (mul_le_mul_of_nonneg_left ?_ heta) (hmargin _)
  rw [← Finset.sum_image (fun a _ b _ h => retainedEdge_injective K hG hK h)]
  exact Finset.sum_le_sum_of_subset_of_nonneg (D.contract_earlier_subset K hG hK e)
    (fun e _ _ => hL e)

/-- Original identity of an edge in an actual induced component. -/
def componentEdge (F : Set (Sym2 V)) (c : Component G F)
    (e : (componentGraph G F c).edgeSet) : G.edgeSet :=
  ⟨e.val.map Subtype.val, internalEdges_subset G F c ⟨e.val,e.property,rfl⟩⟩

 theorem componentEdge_injective (F : Set (Sym2 V)) (c : Component G F) :
    Function.Injective (componentEdge F c) := by
  intro e f h
  exact Subtype.ext (Sym2.map.injective Subtype.val_injective (congrArg Subtype.val h))

 theorem component_earlier_subset [Finite V] [Fintype G.edgeSet] (F : Set (Sym2 V))
    (c : Component G F) (hG : G.IsTree) [Fintype (componentGraph G F c).edgeSet]
    (e : (componentGraph G F c).edgeSet) :
    ((D.component F c hG).earlier e).image (componentEdge F c) ⊆
      D.earlier (componentEdge F c e) := by
  classical
  intro a ha
  obtain ⟨f,hf,rfl⟩ := Finset.mem_image.mp ha
  obtain ⟨_,hs,hr,hn⟩ := Finset.mem_filter.mp hf
  refine Finset.mem_filter.mpr ⟨Finset.mem_univ _,hs,hr,?_⟩
  exact (not_congr (component_strictAncestor_iff G F c hG D.root f e)).mp hn

 theorem component_relativeMargin [Finite V] [Fintype G.edgeSet] (F : Set (Sym2 V))
    (c : Component G F) (hG : G.IsTree) [Fintype (componentGraph G F c).edgeSet]
    (eta : ℝ) (heta : 0≤1+eta) (L : G.edgeSet → ℝ) (hL : ∀e,0≤L e)
    (hmargin : D.RelativeMargin eta L) :
    (D.component F c hG).RelativeMargin eta (fun e => L (componentEdge F c e)) := by
  classical
  intro e
  apply le_trans (mul_le_mul_of_nonneg_left ?_ heta) (hmargin _)
  rw [← Finset.sum_image (fun a _ b _ h => componentEdge_injective F c h)]
  exact Finset.sum_le_sum_of_subset_of_nonneg (D.component_earlier_subset F c hG e)
    (fun e _ _ => hL e)

end Data
end ExactPath.OrderedPattern
