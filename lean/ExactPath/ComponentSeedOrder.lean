import ExactPath.ComponentSubdivisionIdentity
import ExactPath.SubdivisionSubsequenceRatios
import ExactPath.MultiscaleAllocationLimits

namespace ExactPath.ComponentSubdivision
open ComponentQuotient
open scoped BigOperators
open Filter Asymptotics
universe u
variable {V : Type u} (G : SimpleGraph V) (F : Set (Sym2 V))

/-- A common finite container for every actual minor component seed. -/
abbrev MinorVertex (k : G.edgeSet → ℕ) :=
  V ⊕ (Σ e : {e : G.edgeSet // e.val ∉ F},Fin (k e.val))

 theorem seedEdge_injective (c : Component G F) :
    Function.Injective (seedEdge G F c) := by
  intro e f h
  apply Subtype.ext
  apply Sym2.map.injective Subtype.val_injective
  exact congrArg Subtype.val h

/-- Every vertex in an actual seed embeds in the original vertices plus all
minor interiors. No assumed seed order is used. -/
def seedMinorEmbedding (hG : G.IsAcyclic) (k : G.edgeSet → ℕ)
    (c : Component G F) : SeedVertex G F k c ↪ MinorVertex G F k where
  toFun := Sum.elim (fun v => .inl v.val)
    (fun ⟨e,j⟩ => .inr ⟨⟨seedEdge G F c e,seedEdge_not_selected G F hG c e⟩,j⟩)
  inj' := by
    intro x y h
    cases x with
    | inl x => cases y with
      | inl y => exact congrArg Sum.inl (Subtype.ext (Sum.inl.inj h))
      | inr y => cases h
    | inr x => cases y with
      | inl y => cases h
      | inr y =>
        rcases x with ⟨e,i⟩
        rcases y with ⟨f,j⟩
        have he : e=f := seedEdge_injective G F c
          (congrArg (fun z => z.1.val) (Sum.inr.inj h))
        subst f
        have hj : i=j := Fin.ext (congrArg (fun z => z.2.val) (Sum.inr.inj h))
        subst j
        rfl

/-- The actual seed-order bound is uniform over all cut components. -/
theorem seed_order_le [Finite V] (hG : G.IsAcyclic) (k : G.edgeSet → ℕ)
    (c : Component G F) : Nat.card (SeedVertex G F k c) ≤ Nat.card (MinorVertex G F k) :=
  Nat.card_le_card_of_injective (seedMinorEmbedding G F hG k c)
    (seedMinorEmbedding G F hG k c).injective

/-- Exact numerical value of the common seed-order container. -/
theorem minor_order_eq [Fintype V] [Fintype G.edgeSet]
    [DecidablePred (fun e : G.edgeSet => e.val ∉ F)] (k : G.edgeSet → ℕ) :
    Nat.card (MinorVertex G F k) = Nat.card V +
      ∑ e : G.edgeSet, if e.val ∉ F then k e else 0 := by
  classical
  rw [Nat.card_sum,Nat.card_sigma]
  simp only [Nat.card_fin]
  congr 1
  simpa [Finset.sum_filter] using
    (Finset.sum_subtype_eq_sum_filter (s:=Finset.univ) (p:=fun e : G.edgeSet => e.val ∉ F) k)

end ExactPath.ComponentSubdivision
