import ExactPath.LeafInsertionGraceful

namespace ExactPath.LeafInsertion

/-- Raw (unsorted) literal orders reached by valid insertions passing the finite
collision test. The first index is the number of vertices. -/
inductive Reachable : Nat → Order → Prop where
  | singleton : Reachable 1 []
  | step {n es hole parent} : Reachable (n+1) es → hole ≤ n+1 → parent ≤ n+1 →
      parent ≠ hole → accepted (insert es hole parent) = true →
      Reachable (n+2) (insert es hole parent)

/-- Independent semantic history: every extension has an actual graceful
labeling whose vertex order is the literal identity rank order. -/
inductive GracefulHistory : Nat → Order → Prop where
  | singleton : GracefulHistory 1 []
  | step {n es hole parent} : GracefulHistory (n+1) es → hole ≤ n+1 → parent ≤ n+1 →
      parent ≠ hole → IsGracefulOrder (graph (n+2) (insert es hole parent)) (Equiv.refl _) →
      GracefulHistory (n+2) (insert es hole parent)

theorem Reachable.structural {n es} (h : Reachable n es) : LeafHistory n es := by
  induction h with
  | singleton => exact .singleton
  | step _ hh hp hn _ ih => exact .step ih hh hp hn

theorem GracefulHistory.structural {n es} (h : GracefulHistory n es) : LeafHistory n es := by
  induction h with
  | singleton => exact .singleton
  | step _ hh hp hn _ ih => exact .step ih hh hp hn

theorem Reachable.accepted {n es} (h : Reachable n es) : accepted es = true := by
  cases h with
  | singleton => rfl
  | step _ _ _ _ ha => exact ha

/-- Universal soundness for actual trees and actual graceful identity ranks. -/
theorem Reachable.graceful_tree {n es} (h : Reachable (n+1) es) :
    (graph (n+1) es).IsTree ∧ IsGracefulOrder (graph (n+1) es) (Equiv.refl _) :=
  ⟨h.structural.graph_isTree, h.structural.accepted_iff_graceful.mp h.accepted⟩

theorem Reachable.semantic {n es} (h : Reachable n es) : GracefulHistory n es := by
  induction h with
  | singleton => exact .singleton
  | step h hh hp hn ha ih =>
    exact .step ih hh hp hn ((LeafHistory.step h.structural hh hp hn).accepted_iff_graceful.mp ha)

theorem GracefulHistory.reachable {n es} (h : GracefulHistory n es) : Reachable n es := by
  induction h with
  | singleton => exact .singleton
  | step h hh hp hn hg ih =>
    exact .step ih hh hp hn ((LeafHistory.step h.structural hh hp hn).accepted_iff_graceful.mpr hg)

/-- Completeness is with respect to genuine graceful literal insertion
histories, not to an assumption that the executable test accepts. -/
theorem reachable_iff_gracefulHistory {n es} : Reachable n es ↔ GracefulHistory n es :=
  ⟨Reachable.semantic, GracefulHistory.reachable⟩

#print axioms Reachable.graceful_tree
#print axioms reachable_iff_gracefulHistory
end ExactPath.LeafInsertion
