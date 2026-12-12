import ExactPath.OrderedPatternInequalities
import ExactPath.OrderedPatternSides

/-! # Literal finite-sum inheritance in actual minor components -/
namespace ExactPath.OrderedPattern
open ComponentQuotient
open scoped BigOperators
attribute [local instance] Classical.propDecidable
universe u
variable {V : Type u} [Finite V] (G : SimpleGraph V) (F : Set (Sym2 V))
  (c : Component G F) (hG : G.IsTree) (r : V)

 theorem component_earlier_subset
    (edges : Finset (Sym2 V)) (localEdges : Finset (Sym2 (Fiber G F c)))
    (hlocal : ∀e ∈ localEdges, e ∈ (componentGraph G F c).edgeSet)
    (himage : ∀e ∈ localEdges, e.map Subtype.val ∈ edges)
    (side : Sym2 V → Bool) (rank : Sym2 V → ℕ)
    {e : Sym2 (Fiber G F c)} (he : e ∈ localEdges) :
    (earlierNonancestors (componentGraph G F c) (componentRoot G F c hG r) localEdges
      (fun f => side (f.map Subtype.val)) (fun f => rank (f.map Subtype.val)) e).image
        (Sym2.map Subtype.val) ⊆ earlierNonancestors G r edges side rank (e.map Subtype.val) := by
  classical
  intro f hf
  obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp hf
  obtain ⟨ha,hs,hr,hn⟩ := Finset.mem_filter.mp ha
  apply Finset.mem_filter.mpr
  refine ⟨himage a ha,hs,hr,?_⟩
  exact (not_congr (component_strictAncestor_iff G F c hG r
    ⟨a,hlocal a ha⟩ ⟨e,hlocal e he⟩)).mp hn

/-- Minor-component restriction drops precisely nonnegative original summands,
with its nearest root and actual original unordered edges. -/
theorem component_relative_margin
    (edges : Finset (Sym2 V)) (localEdges : Finset (Sym2 (Fiber G F c)))
    (hlocal : ∀e ∈ localEdges, e ∈ (componentGraph G F c).edgeSet)
    (himage : ∀e ∈ localEdges, e.map Subtype.val ∈ edges)
    (side : Sym2 V → Bool) (rank : Sym2 V → ℕ)
    (L : Sym2 V → ℝ) (hL : ∀e ∈ edges, 0 ≤ L e)
    (eta : ℝ) (heta : 0 ≤ 1+eta)
    (margin : ∀e ∈ edges,
      (1+eta) * ∑ f ∈ earlierNonancestors G r edges side rank e, L f ≤ L e)
    {e : Sym2 (Fiber G F c)} (he : e ∈ localEdges) :
    (1+eta) * ∑ f ∈ earlierNonancestors (componentGraph G F c)
      (componentRoot G F c hG r) localEdges (fun f => side (f.map Subtype.val))
      (fun f => rank (f.map Subtype.val)) e, L (f.map Subtype.val) ≤ L (e.map Subtype.val) := by
  classical
  apply le_trans (mul_le_mul_of_nonneg_left ?_ heta) (margin _ (himage e he))
  rw [← Finset.sum_image (fun a _ b _ h => Sym2.map.injective Subtype.val_injective h)]
  apply Finset.sum_le_sum_of_subset_of_nonneg
    (component_earlier_subset G F c hG r edges localEdges hlocal himage side rank he)
  intro f hf _
  exact hL f (Finset.mem_filter.mp hf).1

/-- Parent-before-child edge ranks are inherited at the nearest component root. -/
theorem component_ancestor_order (rank : Sym2 V → ℕ)
    (ordered : ∀e ∈ G.edgeSet, ∀f ∈ G.edgeSet,
      StrictAncestor G r e f → rank e < rank f)
    (e f : (componentGraph G F c).edgeSet)
    (h : StrictAncestor (componentGraph G F c) (componentRoot G F c hG r) e.val f.val) :
    rank (e.val.map Subtype.val) < rank (f.val.map Subtype.val) :=
  ordered _ (internalEdges_subset G F c ⟨e.val,e.property,rfl⟩)
    _ (internalEdges_subset G F c ⟨f.val,f.property,rfl⟩)
    ((component_strictAncestor_iff G F c hG r e f).mp h)

end ExactPath.OrderedPattern
