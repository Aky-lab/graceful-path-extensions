import ExactPath.LeafInsertionSortedHistory

namespace ExactPath.LeafInsertion

/-- Executable bounded candidate enumeration. Checking all bounded parents
rather than just the missing-distance pair is extensionally equivalent below. -/
def children (n : Nat) (es : Order) : List Order :=
  (List.range (n+1)).flatMap fun hole =>
    ((List.range (n+1)).filter fun parent =>
      decide (parent ≠ hole) && accepted (insert es hole parent)).map fun parent =>
        sorted (insert es hole parent)

/-- Unique sorted output states after `k` insertions, hence on `k+1` vertices. -/
def ordersAtEdges : Nat → List Order
  | 0 => [[]]
  | k+1 => ((ordersAtEdges k).flatMap (children (k+1))).dedup

theorem mem_children {n : Nat} {es child : Order} :
    child ∈ children n es ↔
      ∃ hole parent, hole ≤ n ∧ parent ≤ n ∧ parent ≠ hole ∧
        accepted (insert es hole parent) = true ∧ child = sorted (insert es hole parent) := by
  simp only [children, List.mem_flatMap, List.mem_map, List.mem_filter,
    List.mem_range, Bool.and_eq_true, decide_eq_true_eq]
  constructor
  · rintro ⟨hole,hh,parent,⟨hp,hn,ha⟩,rfl⟩
    exact ⟨hole,parent,by omega,by omega,hn,ha,rfl⟩
  · rintro ⟨hole,parent,hh,hp,hn,ha,rfl⟩
    exact ⟨hole,by omega,parent,⟨by omega,hn,ha⟩,rfl⟩

theorem mem_children_python {n : Nat} {es child : Order} (h : IsLeafOrder n es) :
    child ∈ children n es ↔
      ∃ hole parent, hole ≤ n ∧ parent ≤ n ∧ PythonChoice n es hole parent ∧
        child = sorted (insert es hole parent) := by
  rw [mem_children]
  constructor
  · rintro ⟨hole,parent,hh,hp,hn,ha,he⟩
    refine ⟨hole,parent,hh,hp,?_,he⟩
    apply (python_step_iff h hh hp hn).mp
    exact (accepted_sorted _).mpr ha
  · rintro ⟨hole,parent,hh,hp,hc,he⟩
    refine ⟨hole,parent,hh,hp,hc.parent_ne,?_,he⟩
    apply (accepted_sorted _).mp
    exact (python_step_iff h hh hp hc.parent_ne).mpr hc

/-- The executable deduplicated census computes exactly the sorted
singleton-missing-distance specification at every finite order. -/
theorem mem_ordersAtEdges {k : Nat} {es : Order} :
    es ∈ ordersAtEdges k ↔ PythonReachable (k+1) es := by
  induction k generalizing es with
  | zero =>
    constructor
    · intro he
      have : es = [] := by simpa only [ordersAtEdges, List.mem_singleton] using he
      subst es
      exact .singleton
    · intro h
      cases h with
      | singleton => simp [ordersAtEdges]
  | succ k ih =>
    constructor
    · intro he
      obtain ⟨old,ho,hc⟩ := List.mem_flatMap.mp (List.mem_dedup.mp he)
      have hr := ih.mp ho
      obtain ⟨hole,parent,hh,hp,hchoice,rfl⟩ := (mem_children_python hr.isLeafOrder).mp hc
      exact .step hr hh hp hchoice
    · intro hr
      cases hr with
      | step hold hh hp hc =>
        apply List.mem_dedup.mpr
        apply List.mem_flatMap.mpr
        exact ⟨_,ih.mpr hold,(mem_children_python hold.isLeafOrder).mpr ⟨_,_,hh,hp,hc,rfl⟩⟩

theorem ordersAtEdges_nodup (k : Nat) : (ordersAtEdges k).Nodup := by
  cases k with
  | zero => simp [ordersAtEdges]
  | succ k => exact List.nodup_dedup _

theorem enumerated_iff_graceful_history {k : Nat} {es : Order} :
    es ∈ ordersAtEdges k ↔ SortedGracefulHistory (k+1) es :=
  mem_ordersAtEdges.trans pythonReachable_iff_sortedGracefulHistory

#print axioms mem_ordersAtEdges
#print axioms enumerated_iff_graceful_history
end ExactPath.LeafInsertion
