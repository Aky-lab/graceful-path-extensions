import ExactPath.OrderedPatternParentSeparation
import ExactPath.OrderedBranchSourceTheorem

/-! # The finite source theorem uses exactly the invariant actual ancestry -/
namespace ExactPath.OrderedPattern
variable {V : Type} {G : SimpleGraph V} {r : V} (E : RootedEdgeEncoding G r)
  (length : {v : V // v≠r} → ℕ) (positive : ∀e, 0<length e)

 theorem packet_parent_iff (a b : {v : V // v≠r}) :
    (OrderedBranchPacketData.ofRooted E length positive).parent a = some b ↔
      E.parent a.val=b.val := by
  classical
  simp only [OrderedBranchPacketData.ofRooted]
  by_cases hp : E.parent a.val=r
  · simp [hp,Ne.symm b.property]
  · simp [hp,Subtype.ext_iff]

 theorem packet_ancestor_iff (a b : {v : V // v≠r}) :
    (OrderedBranchPacketData.ofRooted E length positive).Ancestor a b ↔
      E.Ancestor a.val b.val := by
  constructor
  · intro h
    have hs := h.swap
    exact hs.lift Subtype.val (by
      intro x y hxy
      exact ⟨y.property,(packet_parent_iff E length positive y x).mp hxy⟩)
  · intro h
    have aux : ∀ {v : V}, E.Ancestor a.val v →
        ∃ hv : v≠r, (OrderedBranchPacketData.ofRooted E length positive).Ancestor a ⟨v,hv⟩ := by
      intro v h
      induction h with
      | refl => exact ⟨a.property,.refl⟩
      | @tail p v h hp ih =>
        obtain ⟨hp',hpath⟩ := ih
        obtain ⟨hv,hpar⟩ := hp
        refine ⟨hv,hpath.head ?_⟩
        exact (packet_parent_iff E length positive ⟨v,hv⟩ ⟨p,hp'⟩).mpr hpar
    exact (aux h).choose_spec

/-- Nonreflexive packet ancestry is literally the actual edge-deletion
ancestry, so all contraction and component preservation theorems apply to the
source construction's own ancestry test. -/
theorem strictAncestor_iff_packet (a b : {v : V // v≠r}) :
    StrictAncestor G r (E.edge a).val (E.edge b).val ↔
      a ≠ b ∧ (OrderedBranchPacketData.ofRooted E length positive).Ancestor a b := by
  rw [strictAncestor_iff_rooted_ancestor,packet_ancestor_iff]

/-- For distinct earlier edges, the packet's nonancestor test is the literal
actual-tree nonancestor test, independently of all subdivision lengths. -/
theorem packet_nonancestor_iff (a b : {v : V // v≠r}) (hne : a≠b) :
    ¬ (OrderedBranchPacketData.ofRooted E length positive).Ancestor a b ↔
      ¬ StrictAncestor G r (E.edge a).val (E.edge b).val := by
  rw [strictAncestor_iff_packet E length positive]
  exact not_congr (and_iff_right hne).symm

end ExactPath.OrderedPattern
