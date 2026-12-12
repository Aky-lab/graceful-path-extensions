import ExactPath.OrderedAsymptoticTheorem
import Mathlib.Data.Finset.Sort

/-! # Finite canonical choices, including length-dependent choices
The natural ranks in `Data` need not be bounded. We compress their order to
`Fin (card edgeSet)` without changing a single earlier-nonancestor set.
-/
namespace ExactPath.OrderedPattern
open ComponentQuotient ComponentSubdivision ComponentAbsorption
open scoped BigOperators

variable {V : Type} [Fintype V] {G : SimpleGraph V} [Fintype G.edgeSet]

/-- A finite code for actual rooted sides and a complete edge order. -/
def FiniteChoice (G : SimpleGraph V) [Fintype G.edgeSet] :=
  { c : V × (G.edgeSet → Bool) × (G.edgeSet → Fin (Fintype.card G.edgeSet)) //
    RootSides G c.1 c.2.1 ∧ Function.Injective c.2.2 ∧
    ∀ e f, StrictAncestor G c.1 e.val f.val → c.2.2 e < c.2.2 f }

noncomputable instance : Fintype (FiniteChoice G) := by
  classical
  unfold FiniteChoice
  infer_instance

namespace FiniteChoice

def data (c : FiniteChoice G) : Data G where
  root := c.val.1
  side := c.val.2.1
  sides := c.property.1
  rank e := (c.val.2.2 e).val
  rank_injective := fun _ _ h => c.property.2.1 (Fin.ext h)
  ancestor_before e f h := c.property.2.2 e f h

end FiniteChoice

namespace Data

noncomputable def compressRank {α : Type} [Fintype α] (rank : α → ℕ)
    (hi : Function.Injective rank) : α ≃ Fin (Fintype.card α) := by
  letI : LinearOrder α := LinearOrder.lift' rank hi
  exact (Fintype.orderIsoFinOfCardEq α rfl).symm.toEquiv

 theorem compressRank_lt {α : Type} [Fintype α] (rank : α → ℕ)
    (hi : Function.Injective rank) (e f : α) :
    compressRank rank hi e < compressRank rank hi f ↔ rank e < rank f := by
  letI : LinearOrder α := LinearOrder.lift' rank hi
  exact (Fintype.orderIsoFinOfCardEq α rfl).symm.lt_iff_lt

noncomputable def finiteRank (D : Data G) : G.edgeSet ≃ Fin (Fintype.card G.edgeSet) :=
  compressRank D.rank D.rank_injective

 theorem finiteRank_lt (D : Data G) (e f : G.edgeSet) :
    D.finiteRank e < D.finiteRank f ↔ D.rank e < D.rank f :=
  compressRank_lt D.rank D.rank_injective e f

noncomputable def finiteChoice (D : Data G) : FiniteChoice G :=
  ⟨(D.root, D.side, D.finiteRank), D.sides, D.finiteRank.injective,
    fun e f h => (D.finiteRank_lt e f).mpr (D.ancestor_before e f h)⟩

 theorem finiteChoice_earlier (D : Data G) (e : G.edgeSet) :
    D.finiteChoice.data.earlier e = D.earlier e := by
  classical
  ext f
  simp only [earlier, Finset.mem_filter, Finset.mem_univ, true_and]
  change (D.side f = D.side e ∧ (D.finiteRank f).val < (D.finiteRank e).val ∧ _) ↔ _
  rw [show (D.finiteRank f).val < (D.finiteRank e).val ↔ D.rank f < D.rank e from
    D.finiteRank_lt f e]
  rfl

 theorem finiteChoice_relativeMargin (D : Data G) (eta : ℝ) (L : G.edgeSet → ℝ) :
    D.finiteChoice.data.RelativeMargin eta L ↔ D.RelativeMargin eta L := by
  simp only [RelativeMargin, finiteChoice_earlier]

end Data

/-- Existence of arbitrary natural ranks reduces exactly to finitely many
actual root/side/order codes. -/
theorem exists_data_margin_iff (eta : ℝ) (L : G.edgeSet → ℝ) :
    (∃ D : Data G, D.RelativeMargin eta L) ↔
      ∃ c : FiniteChoice G, c.data.RelativeMargin eta L := by
  constructor
  · rintro ⟨D, hD⟩
    exact ⟨D.finiteChoice, (D.finiteChoice_relativeMargin eta L).mpr hD⟩
  · rintro ⟨c, hc⟩
    exact ⟨c.data, hc⟩

variable (G) (S : Set G.edgeSet) (hG : G.IsTree)
  [Fintype (quotient G (originalCut G S)).edgeSet] (eta : ℝ)

/-- Root, sides, and order may all depend on the length vector. The resulting
exceptional set is still finite, with no fixed-choice hypothesis. -/
theorem length_dependent_positive_exceptions_finite (heta : 0 < eta) :
    {L : G.edgeSet → ℕ | (∀ e, 0 < L e) ∧ (∀ e, e ∉ S → L e = 1) ∧
      (∃ D : Data (quotient G (originalCut G S)),
        D.RelativeMargin eta (patternValue G hG (originalCut G S)
          (originalCut_subset G S) (fun e => (L e : ℝ)))) ∧
      ¬ Alpha (full G L)}.Finite := by
  classical
  let U := ⋃ c : FiniteChoice (quotient G (originalCut G S)),
    orderedPositiveExceptions G S hG c.data eta
  have hU : U.Finite := Set.finite_iUnion fun c =>
    ordered_positive_exceptions_finite G S hG c.data eta heta
  apply hU.subset
  intro L hL
  obtain ⟨D, hD⟩ := hL.2.2.1
  exact Set.mem_iUnion.mpr ⟨D.finiteChoice, hL.1, hL.2.1,
    (D.finiteChoice_relativeMargin _ _).mpr hD, hL.2.2.2⟩

/-- One total-length threshold works even when all finite choices depend on L. -/
theorem length_dependent_positive_length_threshold (heta : 0 < eta) :
    ∃ N : ℕ, ∀ L : G.edgeSet → ℕ, (∀ e, 0 < L e) →
      (∀ e, e ∉ S → L e = 1) →
      (∃ D : Data (quotient G (originalCut G S)),
        D.RelativeMargin eta (patternValue G hG (originalCut G S)
          (originalCut_subset G S) (fun e => (L e : ℝ)))) →
      N ≤ ∑ e, (L e - 1) → Alpha (full G L) := by
  classical
  let hf := length_dependent_positive_exceptions_finite G S hG eta heta
  let f := hf.toFinset
  refine ⟨f.sup (fun L => ∑ e, (L e - 1)) + 1, ?_⟩
  intro L hpos hoff hmargin htotal
  by_contra hbad
  have hm : L ∈ f := hf.mem_toFinset.mpr ⟨hpos, hoff, hmargin, hbad⟩
  have hb := Finset.le_sup (f := fun L => ∑ e, (L e - 1)) hm
  change (∑ e, (L e - 1)) ≤ f.sup (fun L => ∑ e, (L e - 1)) at hb
  omega

end ExactPath.OrderedPattern
