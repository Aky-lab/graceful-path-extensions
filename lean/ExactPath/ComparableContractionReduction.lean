import ExactPath.ComparableContractionTransport

namespace ExactPath.ComparableContraction
open scoped BigOperators
open PacketContraction QuotientPacket

/-- A fixed-skeleton comparable family has an actual bounded tree contraction
whose counts and ports are chosen before the graceful quotient order. This
records the unconditional numerical and topological part of the reduction. -/
theorem exists_bounded_source_quotient {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (r s : V) (hG : G.IsTree) (hrs : G.Adj r s)
    (L : {v : V // v≠r} → ℕ) (hL : ∀ e,0<L e)
    (hm : 2≤Nat.card G.edgeSet) (R : ℝ) (hR : 1≤R)
    (hcomp : ∀ g,(maxGroupSize (sourceGroupSizes G r s hG hrs L hL):ℝ)/R≤
      sourceGroupSizes G r s hG hrs L hL g)
    (hlarge : comparableSizeBound (Nat.card G.edgeSet) R<
      maxGroupSize (sourceGroupSizes G r s hG hrs L hL)) :
    ∃ k : {v : V // v≠r} → ℕ, (∀ g,0<k g) ∧
      Nat.card (Σ g,Fin (k g))≤comparableQuotientBound (Nat.card G.edgeSet) R ∧
      (treeQuotient G r s hG hrs k).IsTree := by
  obtain ⟨k,hk,hbound,hTree,_⟩ := exists_source_allocation G r s hG hrs L hL hm R hR hcomp hlarge
  refine ⟨k,hk,?_,hTree⟩
  simpa only [Nat.card_sigma,Nat.card_fin] using hbound

end ExactPath.ComparableContraction
