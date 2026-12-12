import ExactPath.ComparableContractionTheorem

namespace ExactPath.ComparableContraction
open scoped BigOperators
open PacketContraction

 theorem quotientBound_le_sizeBound (m : ℕ) (R : ℝ) :
    comparableQuotientBound m R ≤ comparableSizeBound m R := by
  let q := comparableQuotientBound m R
  have hq : q≤q^3 := by
    by_cases h : q=0
    · simp [h]
    · have h1 : 1≤q := by omega
      have h2 : q≤q*q := Nat.le_mul_of_pos_right q (by omega)
      have h3 : q*q≤q*q*q := Nat.le_mul_of_pos_right (q*q) (by omega)
      simpa [pow_succ,pow_two] using h2.trans h3
  exact hq.trans (Nat.le_mul_of_pos_left _ (by positivity))

 theorem source_max_le_order {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (r s : V) (hG : G.IsTree) (hrs : G.Adj r s)
    (L : {v : V // v≠r} → ℕ) (hL : ∀ e,0<L e) :
    maxGroupSize (sourceGroupSizes G r s hG hrs L hL) ≤
      Nat.card (OrderedBranchPacketData.ofRooted (treeEncoding G r hG) L hL).Vertex := by
  let D := OrderedBranchPacketData.ofRooted (treeEncoding G r hG) L hL
  let e := centralVertexEquiv D ⟨s,(G.ne_of_adj hrs).symm⟩
  apply Finset.sup_le
  intro i _
  have hi : Function.Injective (fun j : Fin (sourceGroupSizes G r s hG hrs L hL i) =>
      e.symm ⟨i,j⟩) := by
    intro x y h
    have hh := e.symm.injective h
    exact eq_of_heq (Sigma.mk.inj_iff.mp hh).2
  have hcard := Nat.card_le_card_of_injective _ hi
  simpa only [Nat.card_fin] using hcard

/-- The note's conditional smallest-counterexample consequence. It asserts no
existence of a nongraceful tree: a target minimal among all finite tree orders
must have maximum group size at most the explicit bounded-ratio threshold. -/
theorem smallest_counterexample_bound {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (r s : V) (hG : G.IsTree) (hrs : G.Adj r s)
    (L : {v : V // v≠r} → ℕ) (hL : ∀ e,0<L e)
    (hm : 2≤Nat.card G.edgeSet) (R : ℝ) (hR : 1≤R)
    (hcomp : ∀ g,(maxGroupSize (sourceGroupSizes G r s hG hrs L hL):ℝ)/R≤
      sourceGroupSizes G r s hG hrs L hL g)
    (hbad : ¬Graceful (OrderedBranchPacketData.ofRooted (treeEncoding G r hG) L hL).graph)
    (hminimal : ∀ (W : Type) [Fintype W] (T : SimpleGraph W), T.IsTree →
      Nat.card W < Nat.card (OrderedBranchPacketData.ofRooted (treeEncoding G r hG) L hL).Vertex →
      Graceful T) :
    maxGroupSize (sourceGroupSizes G r s hG hrs L hL) ≤
      comparableSizeBound (Nat.card G.edgeSet) R := by
  classical
  by_contra hn
  have hlarge := Nat.lt_of_not_ge hn
  obtain ⟨k,hk,hbound,hTree,hlift⟩ :=
    finite_reduction_comparable_subdivisions G r s hG hrs L hL hm R hR hcomp hlarge
  apply hbad
  apply hlift
  apply hminimal _ _ hTree
  exact lt_of_le_of_lt hbound (lt_of_le_of_lt (quotientBound_le_sizeBound _ _)
    (lt_of_lt_of_le hlarge (source_max_le_order G r s hG hrs L hL)))

end ExactPath.ComparableContraction
