import ExactPath.LeafInsertionMissingLength

namespace ExactPath.LeafInsertion

/-- The mathematical branch condition in the published Python generator,
including the singleton-unpack requirement and the two parent positions. -/
def PythonChoice (n : Nat) (es : Order) (hole parent : Nat) : Prop :=
  ∃ missing, (lengths (shifted hole es)).toFinset.card = n-1 ∧
    missingLengths n hole es = {missing} ∧
    (parent + missing = hole ∨ hole + missing = parent)

theorem PythonChoice.parent_ne {n es hole parent} (h : PythonChoice n es hole parent) :
    parent ≠ hole := by
  obtain ⟨missing,_,hm,hp⟩ := h
  have hmem : missing ∈ missingLengths n hole es := by simp [hm]
  have hb := (Finset.mem_Icc.mp (Finset.mem_sdiff.mp hmem).1).1
  omega

/-- Sorted outputs of the literal singleton-missing-distance procedure.
Indices count vertices, and both enumeration bounds are explicit. -/
inductive PythonReachable : Nat → Order → Prop where
  | singleton : PythonReachable 1 []
  | step {n es hole parent} : PythonReachable (n+1) es → hole ≤ n+1 → parent ≤ n+1 →
      PythonChoice (n+1) es hole parent → PythonReachable (n+2) (sorted (insert es hole parent))

/-- Independent sorted histories requiring actual graceful identity ranks at
every extension, without the executable collision or missing-length tests. -/
inductive SortedGracefulHistory : Nat → Order → Prop where
  | singleton : SortedGracefulHistory 1 []
  | step {n es hole parent} : SortedGracefulHistory (n+1) es → hole ≤ n+1 → parent ≤ n+1 →
      parent ≠ hole →
      IsGracefulOrder (graph (n+2) (sorted (insert es hole parent))) (Equiv.refl _) →
      SortedGracefulHistory (n+2) (sorted (insert es hole parent))

theorem PythonReachable.isLeafOrder {n es} (h : PythonReachable n es) : IsLeafOrder n es := by
  induction h with
  | singleton => exact LeafHistory.singleton.isLeafOrder
  | step _ hh hp hc ih => exact ih.sorted_insert hh hp hc.parent_ne

theorem SortedGracefulHistory.isLeafOrder {n es} (h : SortedGracefulHistory n es) :
    IsLeafOrder n es := by
  induction h with
  | singleton => exact LeafHistory.singleton.isLeafOrder
  | step _ hh hp hn _ ih => exact ih.sorted_insert hh hp hn

theorem PythonReachable.accepted {n es} (h : PythonReachable n es) : accepted es = true := by
  cases h with
  | singleton => rfl
  | step h hh hp hc => exact (python_step_iff h.isLeafOrder hh hp hc.parent_ne).mpr hc

theorem PythonReachable.graceful_tree {n es} (h : PythonReachable (n+1) es) :
    (graph (n+1) es).IsTree ∧ IsGracefulOrder (graph (n+1) es) (Equiv.refl _) :=
  ⟨h.isLeafOrder.graph_isTree, h.isLeafOrder.accepted_iff_graceful.mp h.accepted⟩

theorem PythonReachable.semantic {n es} (h : PythonReachable n es) :
    SortedGracefulHistory n es := by
  induction h with
  | singleton => exact .singleton
  | step h hh hp hc ih =>
    have hout := h.isLeafOrder.sorted_insert hh hp hc.parent_ne
    have ha := (python_step_iff h.isLeafOrder hh hp hc.parent_ne).mpr hc
    exact .step ih hh hp hc.parent_ne (hout.accepted_iff_graceful.mp ha)

theorem SortedGracefulHistory.reachable {n es} (h : SortedGracefulHistory n es) :
    PythonReachable n es := by
  induction h with
  | singleton => exact .singleton
  | step h hh hp hn hg ih =>
    have hout := h.isLeafOrder.sorted_insert hh hp hn
    have ha := hout.accepted_iff_graceful.mpr hg
    exact .step ih hh hp ((python_step_iff h.isLeafOrder hh hp hn).mp ha)

/-- Sorted singleton-missing-distance generation is complete exactly for
sorted graceful leaf-insertion histories. This is a mathematical specification
of the Python procedure, not a verification of the Python runtime. -/
theorem pythonReachable_iff_sortedGracefulHistory {n es} :
    PythonReachable n es ↔ SortedGracefulHistory n es :=
  ⟨PythonReachable.semantic, SortedGracefulHistory.reachable⟩

#print axioms PythonReachable.graceful_tree
#print axioms pythonReachable_iff_sortedGracefulHistory
end ExactPath.LeafInsertion
