import ExactPath.ValleyPatternWeights

/-! # Weighted guards survive actual contraction -/
namespace ExactPath.ValleyPattern
open ComponentQuotient
universe u
variable {V : Type u} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
variable (P : Spine G) (K : Set (Sym2 V)) (hT : G.IsTree) (hK : K ⊆ G.edgeSet)

/-- The local inequalities on original edges become the same local inequalities
on the actual quotient spine, with its derived attachments and edge weights. -/
theorem contracted_weighted_guards (weight : Sym2 V → ℝ) (hg : P.Guards G weight)
    (keep : ∀ v : P.Off, s(v.val,P.attachment G v) ∈ K →
      ∀ y, G.Adj (P.attachment G v) y → s(P.attachment G v,y) ∈ K) :
    (contractedSpine G P K hT hK).Guards (quotient G K)
      (quotientRawWeight G K hT.isAcyclic hK weight) := by
  classical
  intro c d hcd
  obtain ⟨v,hv,_⟩ := contracted_off_exists_unique G P K hT hK c.val c.property
  have hatt := contracted_attachment_eq G P K hT hK c v hv.1 hv.2
  rw [hatt] at hcd
  obtain ⟨y,hy,he⟩ := (retained_junction_adj_iff G K hT.isAcyclic hK (keep v hv.1) d).mp hcd
  change quotientRawWeight G K hT.isAcyclic hK weight
      s(c.val,(contractedSpine G P K hT hK).attachment (quotient G K) c) ≤
    quotientRawWeight G K hT.isAcyclic hK weight
      s((contractedSpine G P K hT hK).attachment (quotient G K) c,d)
  rw [hatt,← hv.2,← he,
    quotientRawWeight_selected G K hT.isAcyclic hK weight hv.1,
    quotientRawWeight_selected G K hT.isAcyclic hK weight (keep v hv.1 y hy)]
  exact hg v y hy

/-- Positive-limit contraction requires no separate retention or guard
provider: the original local inequalities force both conclusions. -/
theorem positive_weighted_guards (weight : Sym2 V → ℝ) (hg : P.Guards G weight) :
    (contractedSpine G P (positiveCut G weight) hT (positiveCut_subset G weight)).Guards
      (quotient G (positiveCut G weight))
      (quotientRawWeight G (positiveCut G weight) hT.isAcyclic (positiveCut_subset G weight) weight) :=
  contracted_weighted_guards G P (positiveCut G weight) hT (positiveCut_subset G weight)
    weight hg (positiveCut_guards G P weight hg)

end ExactPath.ValleyPattern
