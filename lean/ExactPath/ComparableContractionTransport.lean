import ExactPath.ComparableContractionSource

set_option maxHeartbeats 800000

namespace ExactPath.ComparableContraction
open scoped BigOperators
open PacketContraction QuotientPacket

variable {V : Type} [Fintype V] [DecidableEq V]
  (G : SimpleGraph V) (r s : V) (hG : G.IsTree) (hrs : G.Adj r s)
  (L : {v : V // v≠r} → ℕ) (hL : ∀ e,0<L e)
  (k : {v : V // v≠r} → ℕ)

/-- The numerical sparse-incidence bound applies to this exact contracted tree. -/
theorem source_quotient_degree
    [DecidableRel (treeQuotient G r s hG hrs k).Adj] (v : Σ e,Fin (k e)) :
    (treeQuotient G r s hG hrs k).degree v≤2*Nat.card G.edgeSet := by
  classical
  have hh := rooted_quotient_degree (treeEncoding G r hG) (fun _ => 1)
    (fun _ => Nat.zero_lt_one) ⟨s,(G.ne_of_adj hrs).symm⟩
    (rooted_central_parent (treeEncoding G r hG) hrs _ _) k v
  rw [← SimpleGraph.card_neighborSet_eq_degree,← Nat.card_eq_fintype_card] at hh ⊢
  simpa only [treeQuotient,treeSkeleton,Skeleton.quotient] using hh

/-- Corrected sizes in the physical depth order reconstruct the prescribed
original subdivision, retaining the quotient fixed before its graceful order. -/
noncomputable def correctedSourceIso {h : ℕ}
    (g : GracefulLabeling (treeQuotient G r s hG hrs k) h)
    (H : ℕ) (p : Fin (h+1) → ℕ) (d : Fin (Nat.card G.edgeSet) → ℤ)
    (C : CorrectedComparableBaseline
      (depthName (sourceGroupEquiv G r hG) k (depth g)) H p
      (fun i => sourceGroupSizes G r s hG hrs L hL ((sourceGroupEquiv G r hG).symm i)) d) :
    QuotientPacket.graph (treeQuotient G r s hG hrs k)
      (fun v => Fin (C.lower (depth g v)+C.upper (depth g v)))
      (fun _ => SimpleGraph.pathGraph _)
      (((treeSkeleton G r s hG hrs).boolPorts k).map (fun v =>
        pathTip (C.lower (depth g v)+C.upper (depth g v))
          (by have := C.size_ge_two (depth g v); omega))) ≃g
    (OrderedBranchPacketData.ofRooted (treeEncoding G r hG) L hL).graph := by
  have ht := (corrected_piece_totals (sourceGroupEquiv G r hG) k (depth g) H p _ d C).2
  apply treePacketIso G r s hG hrs L hL k
    (fun e j => C.lower (depth g ⟨e,j⟩)+C.upper (depth g ⟨e,j⟩))
    (fun e j => lt_of_lt_of_le (by omega : 0<2) (C.size_ge_two (depth g ⟨e,j⟩)))
  intro e
  simpa only [Equiv.symm_apply_apply] using ht e

/-- Any graceful labeling delivered by the corrected packet construction
transports to the exact source subdivision, not a same-order replacement. -/
theorem corrected_source_graceful {h : ℕ}
    (g : GracefulLabeling (treeQuotient G r s hG hrs k) h)
    (H : ℕ) (p : Fin (h+1) → ℕ) (d : Fin (Nat.card G.edgeSet) → ℤ)
    (C : CorrectedComparableBaseline
      (depthName (sourceGroupEquiv G r hG) k (depth g)) H p
      (fun i => sourceGroupSizes G r s hG hrs L hL ((sourceGroupEquiv G r hG).symm i)) d)
    (hpacket : Graceful (QuotientPacket.graph (treeQuotient G r s hG hrs k)
      (fun v => Fin (C.lower (depth g v)+C.upper (depth g v)))
      (fun _ => SimpleGraph.pathGraph _)
      (((treeSkeleton G r s hG hrs).boolPorts k).map (fun v =>
        pathTip (C.lower (depth g v)+C.upper (depth g v))
          (by have := C.size_ge_two (depth g v); omega))))) :
    Graceful (OrderedBranchPacketData.ofRooted (treeEncoding G r hG) L hL).graph :=
  (graceful_iso_iff (correctedSourceIso G r s hG hrs L hL k g H p d C)).mp hpacket

end ExactPath.ComparableContraction
