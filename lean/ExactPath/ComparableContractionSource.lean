import ExactPath.ComparableContractionPrepared

namespace ExactPath.ComparableContraction
open scoped BigOperators
open PacketContraction

variable {V : Type} [Fintype V] [DecidableEq V]
  (G : SimpleGraph V) (r s : V) (hG : G.IsTree) (hrs : G.Adj r s)

/-- Original edges are enumerated only by deriving the actual edge bijection;
no finite numbering is supplied as a hypothesis. -/
noncomputable def sourceGroupEquiv : {v : V // v≠r} ≃ Fin (Nat.card G.edgeSet) :=
  (Fintype.equivFin _).trans (finCongr (by
    have h := rooted_group_card (treeEncoding G r hG)
    rw [Nat.card_eq_fintype_card] at h
    exact h))

noncomputable def sourceGroupSizes (L : {v : V // v≠r} → ℕ) (hL : ∀ e,0<L e) :
    {v : V // v≠r} → ℕ :=
  centralLengths (OrderedBranchPacketData.ofRooted (treeEncoding G r hG) L hL)
    ⟨s,(G.ne_of_adj hrs).symm⟩

/-- The actual original groups have central size `L+1` and all other sizes `L`. -/
theorem sourceGroupSizes_eq (L : {v : V // v≠r} → ℕ) (hL : ∀ e,0<L e)
    (e : {v : V // v≠r}) :
    sourceGroupSizes G r s hG hrs L hL e =
      if e.val=s then L e+1 else L e := by
  simp only [sourceGroupSizes,centralLengths,OrderedBranchPacketData.ofRooted]
  split_ifs <;> simp_all [Subtype.ext_iff]

/-- An actual tree, its selected central edge and comparable prescribed lengths
admit bounded positive counts and corrected sizes for every later depth order. -/
theorem exists_source_allocation (L : {v : V // v≠r} → ℕ) (hL : ∀ e,0<L e)
    (hm : 2≤Nat.card G.edgeSet) (R : ℝ) (hR : 1≤R)
    (hcomp : ∀ g,(maxGroupSize (sourceGroupSizes G r s hG hrs L hL):ℝ)/R≤
      sourceGroupSizes G r s hG hrs L hL g)
    (hlarge : comparableSizeBound (Nat.card G.edgeSet) R<
      maxGroupSize (sourceGroupSizes G r s hG hrs L hL)) :
    ∃ k : {v : V // v≠r} → ℕ, (∀ g,0<k g) ∧
      (∑ g,k g)≤comparableQuotientBound (Nat.card G.edgeSet) R ∧
      (treeQuotient G r s hG hrs k).IsTree ∧
    ∀ q (dpt : (Σ g,Fin (k g)) ≃ Fin q),
    ∃ p : Fin q → ℕ, (∀ i,p i≤1) ∧
    let SN := fun i => sourceGroupSizes G r s hG hrs L hL ((sourceGroupEquiv G r hG).symm i)
    let H := ∑ g,SN g/2
    let d : Fin (Nat.card G.edgeSet) → ℤ := fun g => (SN g/2:ℕ) -
      (∑ i,if depthName (sourceGroupEquiv G r hG) k dpt i=g then
        (PieceBaseline.lower H i:ℤ) else 0)
    100*((q:ℝ)+1)^2+200*((Nat.card G.edgeSet:ℝ)+1)^2*(∑ g,|(d g:ℝ)|)≤(H/q:ℕ) ∧
    Nonempty (CorrectedComparableBaseline (depthName (sourceGroupEquiv G r hG) k dpt) H p SN d) := by
  obtain ⟨k,hk,_,hbound,hflex⟩ := exists_max_flexible_allocation (sourceGroupEquiv G r hG)
    hm R hR (sourceGroupSizes G r s hG hrs L hL) hcomp hlarge
  exact ⟨k,hk,hbound,treeQuotient_isTree G r s hG hrs k hk,hflex⟩

end ExactPath.ComparableContraction
