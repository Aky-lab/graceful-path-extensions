import ExactPath.LeafInsertionHoleShift

namespace ExactPath.LeafInsertion

/-- Finite edge-list walk, independent of an executable acceptance test. -/
inductive Walk (es : Order) : Nat → Nat → Prop where
  | refl (a : Nat) : Walk es a a
  | step {a b c : Nat} : Adj es a b → Walk es b c → Walk es a c

theorem Adj.symm {es : Order} {a b : Nat} (h : Adj es a b) : Adj es b a :=
  ⟨Ne.symm h.1, h.2.symm⟩

theorem Walk.trans {es : Order} {a b c : Nat} (h : Walk es a b) (k : Walk es b c) :
    Walk es a c := by
  induction h generalizing c with
  | refl => exact k
  | step hab _ ih => exact .step hab (ih k)

theorem Walk.symm {es : Order} {a b : Nat} (h : Walk es a b) : Walk es b a := by
  induction h with
  | refl => exact .refl _
  | step hab _ ih => exact ih.trans (.step hab.symm (.refl _))

theorem Walk.insert {es : Order} {a b : Nat} (h : Walk es a b) (hole parent : Nat) :
    Walk (insert es hole parent) (shift hole a) (shift hole b) := by
  induction h with
  | refl => exact .refl _
  | step hab _ ih => exact .step ((insert_old_adj es hole parent _ _).mpr hab) ih

def ConnectedOn (n : Nat) (es : Order) : Prop :=
  ∀ a, a < n → ∀ b, b < n → Walk es a b

/-- A literal valid leaf insertion preserves connectedness on the entire
vertex palette. The parent cannot be the new hole; no graceful hypothesis is
needed for this structural statement. -/
theorem connected_insert {n hole parent : Nat} {es : Order}
    (hc : ConnectedOn n es) (hh : hole ≤ n) (hp : parent ≤ n) (hne : parent ≠ hole) :
    ConnectedOn (n+1) (insert es hole parent) := by
  obtain ⟨oldParent, hop, heq⟩ := (shift_image hh).mpr ⟨by omega, hne⟩
  have toParent : ∀ a, a < n+1 → Walk (insert es hole parent) a parent := by
    intro a ha
    by_cases he : a = hole
    · subst a
      exact .step ((insert_hole_adj es hole parent parent hne).mpr rfl) (.refl _)
    · obtain ⟨old, ho, hoEq⟩ := (shift_image hh).mpr ⟨ha, he⟩
      have hw := (hc old ho oldParent hop).insert hole parent
      simpa only [hoEq, heq] using hw
  intro a ha b hb
  exact (toParent a ha).trans (toParent b hb).symm

/-- Structural histories include every legal sequence of literal leaf
insertions, whether or not the rank order remains graceful. -/
inductive LeafHistory : Nat → Order → Prop where
  | singleton : LeafHistory 1 []
  | step {n es hole parent} : LeafHistory n es → hole ≤ n → parent ≤ n →
      parent ≠ hole → LeafHistory (n+1) (insert es hole parent)

theorem LeafHistory.connected {n es} (h : LeafHistory n es) : ConnectedOn n es := by
  induction h with
  | singleton =>
    intro a ha b hb
    have : a = b := by omega
    subst b
    exact .refl _
  | step _ hh hp hn ih => exact connected_insert ih hh hp hn

#print axioms connected_insert
#print axioms LeafHistory.connected
end ExactPath.LeafInsertion
