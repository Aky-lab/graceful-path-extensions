import ExactPath.OrderedPatternContraction
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Real.Basic

/-! # Inheritance of the literal earlier-nonancestor inequalities

The retained edges remain their original `Sym2` names. The contracted test
uses actual quotient ancestry, not a supplied relation on these names.
-/
namespace ExactPath.OrderedPattern
open ComponentQuotient
open scoped BigOperators
attribute [local instance] Classical.propDecidable
universe u
variable {V : Type u} (G : SimpleGraph V)

/-- Literal earlier edges on the same side, excluding strict ancestors. -/
noncomputable def earlierNonancestors (r : V) (edges : Finset (Sym2 V))
    (side : Sym2 V → Bool) (rank : Sym2 V → ℕ) (e : Sym2 V) : Finset (Sym2 V) := by
  classical
  exact edges.filter (fun f => side f = side e ∧ rank f < rank e ∧
    ¬ StrictAncestor G r f e)

/-- Every summand in a restricted contracted instance is an original summand.
This uses the proved ancestry invariance on the actual contracted graph. -/
theorem contracted_earlier_subset (r : V) (edges kept : Finset (Sym2 V))
    (hkeep : kept ⊆ edges) (hG : G.IsAcyclic)
    (hE : ∀ e ∈ edges, e ∈ G.edgeSet)
    (side : Sym2 V → Bool) (rank : Sym2 V → ℕ) {e : Sym2 V} (he : e ∈ kept) :
    kept.filter (fun f => side f = side e ∧ rank f < rank e ∧
      ¬ StrictAncestor (quotient G (↑kept : Set (Sym2 V)))
        (componentOf G (↑kept : Set (Sym2 V)) r)
        (f.map (componentOf G (↑kept : Set (Sym2 V))))
        (e.map (componentOf G (↑kept : Set (Sym2 V))))) ⊆
      earlierNonancestors G r edges side rank e := by
  classical
  intro f hf
  obtain ⟨hf,hs,hr,ha⟩ := Finset.mem_filter.mp hf
  apply Finset.mem_filter.mpr
  refine ⟨hkeep hf,hs,hr,?_⟩
  exact (not_congr (contraction_strictAncestor_iff G (↑kept : Set (Sym2 V)) hG
    (fun e he => hE e (hkeep he)) r hf he)).mp ha

/-- Dropping nonnegative bounded coordinates preserves the original relative
margin, with the exact quotient root, original side names and restricted order. -/
theorem contraction_relative_margin (r : V) (edges kept : Finset (Sym2 V))
    (hkeep : kept ⊆ edges) (hG : G.IsAcyclic)
    (hE : ∀ e ∈ edges, e ∈ G.edgeSet)
    (side : Sym2 V → Bool) (rank : Sym2 V → ℕ)
    (L : Sym2 V → ℝ) (hL : ∀e ∈ edges, 0 ≤ L e)
    (eta : ℝ) (heta : 0 ≤ 1+eta)
    (margin : ∀e ∈ edges,
      (1+eta) * ∑ f ∈ earlierNonancestors G r edges side rank e, L f ≤ L e)
    {e : Sym2 V} (he : e ∈ kept) :
    (1+eta) * ∑ f ∈ kept.filter (fun f => side f = side e ∧ rank f < rank e ∧
      ¬ StrictAncestor (quotient G (↑kept : Set (Sym2 V)))
        (componentOf G (↑kept : Set (Sym2 V)) r)
        (f.map (componentOf G (↑kept : Set (Sym2 V))))
        (e.map (componentOf G (↑kept : Set (Sym2 V))))), L f ≤ L e := by
  classical
  apply le_trans (mul_le_mul_of_nonneg_left ?_ heta) (margin e (hkeep he))
  apply Finset.sum_le_sum_of_subset_of_nonneg
    (contracted_earlier_subset G r edges kept hkeep hG hE side rank he)
  intro f hf _
  exact hL f (Finset.mem_filter.mp hf).1

/-- Parent-before-child ranks remain so on the actual contracted tree. -/
theorem contraction_ancestor_order (r : V) (K : Set (Sym2 V))
    (hG : G.IsAcyclic) (hK : K ⊆ G.edgeSet) (rank : Sym2 V → ℕ)
    (ordered : ∀e ∈ K, ∀f ∈ K, StrictAncestor G r e f → rank e < rank f)
    {e f : Sym2 V} (he : e ∈ K) (hf : f ∈ K)
    (h : StrictAncestor (quotient G K) (componentOf G K r)
      (e.map (componentOf G K)) (f.map (componentOf G K))) : rank e < rank f :=
  ordered e he f hf ((contraction_strictAncestor_iff G K hG hK r he hf).mp h)

end ExactPath.OrderedPattern
