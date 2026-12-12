import ExactPath.ComparableContractionTransport
import ExactPath.GeneralPacketComparableLift

namespace ExactPath.ComparableContraction
open scoped BigOperators
open PacketContraction QuotientPacket

/-- Finite reduction for the exact comparable simultaneous subdivision of an
actual finite tree. The bounded contraction is fixed before its graceful order;
its corrected path sizes are chosen afterward without changing shape or ports.
This is a reduction, not a claim that all smaller quotients are graceful. -/
theorem finite_reduction_comparable_subdivisions {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (r s : V) (hG : G.IsTree) (hrs : G.Adj r s)
    (L : {v : V // v≠r} → ℕ) (hL : ∀ e,0<L e)
    (hm : 2≤Nat.card G.edgeSet) (R : ℝ) (hR : 1≤R)
    (hcomp : ∀ g,(maxGroupSize (sourceGroupSizes G r s hG hrs L hL):ℝ)/R≤
      sourceGroupSizes G r s hG hrs L hL g)
    (hlarge : comparableSizeBound (Nat.card G.edgeSet) R<
      maxGroupSize (sourceGroupSizes G r s hG hrs L hL)) :
    ∃ k : {v : V // v≠r} → ℕ, (∀ g,0<k g) ∧
      Nat.card (Σ g,Fin (k g))≤comparableQuotientBound (Nat.card G.edgeSet) R ∧
      (treeQuotient G r s hG hrs k).IsTree ∧
      (Graceful (treeQuotient G r s hG hrs k) →
        Graceful (OrderedBranchPacketData.ofRooted (treeEncoding G r hG) L hL).graph) := by
  classical
  obtain ⟨k,hk,hbound,hTree,hflex⟩ := exists_source_allocation G r s hG hrs L hL hm R hR hcomp hlarge
  refine ⟨k,hk,by simpa only [Nat.card_sigma,Nat.card_fin] using hbound,hTree,?_⟩
  rintro ⟨h,⟨g⟩⟩
  obtain ⟨p,hp,hbudget,⟨C⟩⟩ := hflex (h+1) (depth g)
  have hpacket := corrected_comparable_path_lift g hTree C hp
    (source_quotient_degree G r s hG hrs k) hbudget ((treeSkeleton G r s hG hrs).boolPorts k)
  exact corrected_source_graceful G r s hG hrs L hL k g _ p _ C hpacket

/-- Translate a length attached to each actual original edge into the canonical
rooted coordinates through the proved original-edge bijection. -/
noncomputable def actualEdgeLengths {V : Type} [Fintype V]
    (G : SimpleGraph V) (r : V) (hG : G.IsTree) (L : G.edgeSet → ℕ) :
    {v : V // v≠r} → ℕ := fun e => L ((treeEncoding G r hG).edge e)

theorem actualEdgeLengths_positive {V : Type} [Fintype V]
    (G : SimpleGraph V) (r : V) (hG : G.IsTree) (L : G.edgeSet → ℕ)
    (hL : ∀ e,0<L e) : ∀ e,0<actualEdgeLengths G r hG L e :=
  fun e => hL ((treeEncoding G r hG).edge e)

/-- The same reduction with lengths supplied on the actual original edge set,
not a caller-provided numbering, rooted representation or subdivision isomorphism. -/
theorem finite_reduction_actual_edge_lengths {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (r s : V) (hG : G.IsTree) (hrs : G.Adj r s)
    (L : G.edgeSet → ℕ) (hL : ∀ e,0<L e)
    (hm : 2≤Nat.card G.edgeSet) (R : ℝ) (hR : 1≤R)
    (hcomp : ∀ g,(maxGroupSize (sourceGroupSizes G r s hG hrs
      (actualEdgeLengths G r hG L) (actualEdgeLengths_positive G r hG L hL)):ℝ)/R≤
      sourceGroupSizes G r s hG hrs (actualEdgeLengths G r hG L)
        (actualEdgeLengths_positive G r hG L hL) g)
    (hlarge : comparableSizeBound (Nat.card G.edgeSet) R<
      maxGroupSize (sourceGroupSizes G r s hG hrs (actualEdgeLengths G r hG L)
        (actualEdgeLengths_positive G r hG L hL))) :
    ∃ k : {v : V // v≠r} → ℕ, (∀ g,0<k g) ∧
      Nat.card (Σ g,Fin (k g))≤comparableQuotientBound (Nat.card G.edgeSet) R ∧
      (treeQuotient G r s hG hrs k).IsTree ∧
      (Graceful (treeQuotient G r s hG hrs k) →
        Graceful (OrderedBranchPacketData.ofRooted (treeEncoding G r hG)
          (actualEdgeLengths G r hG L) (actualEdgeLengths_positive G r hG L hL)).graph) :=
  finite_reduction_comparable_subdivisions G r s hG hrs (actualEdgeLengths G r hG L)
    (actualEdgeLengths_positive G r hG L hL) hm R hR hcomp hlarge

end ExactPath.ComparableContraction
