import ExactPath.ValleyPatternArmOrder
import ExactPath.ValleyPatternLeafContraction

/-! # Actual weighted guards and selected-edge length transport -/
namespace ExactPath.ValleyPattern
open ComponentQuotient
universe u
variable {V : Type u} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
variable (P : Spine G)

/-- Local source guards on actual edges. At a subcubic spine junction this
says exactly that the two spine edges are at least its pendant edge. The
pendant itself also appears, with its tautological self-inequality. -/
def Spine.Guards (weight : Sym2 V → ℝ) : Prop :=
  ∀ v : P.Off, ∀ y, G.Adj (P.attachment G v) y →
    weight s(v.val,P.attachment G v) ≤ weight s(P.attachment G v,y)

/-- The actual positive-limit cut, with no edges outside the source graph. -/
def positiveCut (weight : Sym2 V → ℝ) : Set (Sym2 V) :=
  {e | e ∈ G.edgeSet ∧ 0 < weight e}

 theorem positiveCut_subset (weight : Sym2 V → ℝ) : positiveCut G weight ⊆ G.edgeSet :=
  fun _ h => h.1

/-- Positive-limit arms automatically retain all actual incident guards.
The combinatorial contraction theorem's retention premise is derived here. -/
theorem positiveCut_guards (weight : Sym2 V → ℝ) (hg : P.Guards G weight)
    (v : P.Off) (hv : s(v.val,P.attachment G v) ∈ positiveCut G weight)
    (y : V) (hy : G.Adj (P.attachment G v) y) :
    s(P.attachment G v,y) ∈ positiveCut G weight :=
  ⟨hy,hv.2.trans_le (hg v y hy)⟩

variable (K : Set (Sym2 V)) (hG : G.IsAcyclic) (hK : K ⊆ G.edgeSet)

/-- Quotient edge weights are transported along the proved actual selected
edge bijection, rather than supplied by a quotient-length provider. -/
noncomputable def quotientWeight (weight : Sym2 V → ℝ) : (quotient G K).edgeSet → ℝ :=
  fun e => weight ((selectedEdgeEquiv G K hG hK).symm e).val

 theorem quotientWeight_selected (weight : Sym2 V → ℝ) (e : K) :
    quotientWeight G K hG hK weight (selectedEdgeEquiv G K hG hK e) = weight e.val := by
  simp only [quotientWeight,Equiv.symm_apply_apply]

/-- Actual retained pendant edge, with its original source edge identity. -/
noncomputable def retainedPendantEdge (v : P.Off)
    (hv : s(v.val,P.attachment G v) ∈ K) : (quotient G K).edgeSet :=
  selectedEdgeEquiv G K hG hK ⟨s(v.val,P.attachment G v),hv⟩

@[simp] theorem retainedPendantEdge_val (v : P.Off)
    (hv : s(v.val,P.attachment G v) ∈ K) :
    (retainedPendantEdge G P K hG hK v hv).val =
      s(componentOf G K v.val,componentOf G K (P.attachment G v)) := rfl

 theorem retainedPendantWeight (weight : Sym2 V → ℝ) (v : P.Off)
    (hv : s(v.val,P.attachment G v) ∈ K) :
    quotientWeight G K hG hK weight (retainedPendantEdge G P K hG hK v hv) =
      weight s(v.val,P.attachment G v) :=
  quotientWeight_selected G K hG hK weight ⟨s(v.val,P.attachment G v),hv⟩

/-- Extend the actual quotient edge weight by zero off the edge set, so that
local source predicates may be stated on unordered endpoints directly. -/
noncomputable def quotientRawWeight (weight : Sym2 V → ℝ) : Sym2 (Component G K) → ℝ := by
  classical
  exact fun e => if he : e ∈ (quotient G K).edgeSet then quotientWeight G K hG hK weight ⟨e,he⟩ else 0

 theorem quotientRawWeight_selected (weight : Sym2 V → ℝ) {x y : V}
    (he : s(x,y) ∈ K) :
    quotientRawWeight G K hG hK weight s(componentOf G K x,componentOf G K y) = weight s(x,y) := by
  classical
  have ha : s(componentOf G K x,componentOf G K y) ∈ (quotient G K).edgeSet :=
    quotient_adj_of_selected G K hG hK he
  rw [quotientRawWeight,dif_pos ha]
  have hh : (⟨s(componentOf G K x,componentOf G K y),ha⟩ : (quotient G K).edgeSet) =
      selectedEdgeEquiv G K hG hK ⟨s(x,y),he⟩ := rfl
  rw [hh,quotientWeight_selected]

end ExactPath.ValleyPattern
