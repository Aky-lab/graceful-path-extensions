import ExactPath.LeafInsertionPythonStep
import Mathlib.Order.Interval.Finset.Nat

namespace ExactPath.LeafInsertion

/-- A literal structural order with arbitrary edge-list order, including
sorted orders. Only permutation is quotiented; vertex ranks are unchanged. -/
def IsLeafOrder (n : Nat) (es : Order) : Prop :=
  ∃ raw, LeafHistory n raw ∧ es.Perm raw

theorem LeafHistory.isLeafOrder {n es} (h : LeafHistory n es) : IsLeafOrder n es :=
  ⟨es,h,List.Perm.refl _⟩

theorem IsLeafOrder.bounded {n es} (h : IsLeafOrder n es) : Bounded n es := by
  obtain ⟨raw,hr,hp⟩ := h
  intro e he
  exact hr.bounded e (hp.mem_iff.mp he)

theorem IsLeafOrder.oriented {n es} (h : IsLeafOrder n es) : Oriented es := by
  obtain ⟨raw,hr,hp⟩ := h
  intro e he
  exact hr.oriented e (hp.mem_iff.mp he)

theorem IsLeafOrder.edge_count {n es} (h : IsLeafOrder n es) : es.length + 1 = n := by
  obtain ⟨raw,hr,hp⟩ := h
  rw [hp.length_eq]
  exact hr.edge_count

theorem IsLeafOrder.sorted_insert {n es hole parent} (h : IsLeafOrder n es)
    (hh : hole ≤ n) (hp : parent ≤ n) (hn : parent ≠ hole) :
    IsLeafOrder (n+1) (sorted (insert es hole parent)) := by
  obtain ⟨raw,hr,he⟩ := h
  refine ⟨insert raw hole parent, .step hr hh hp hn, ?_⟩
  exact (sorted_perm _).trans (List.Perm.cons _ (he.map (shiftEdge hole)))

theorem IsLeafOrder.graph_isTree {n es} (h : IsLeafOrder n es) : (graph n es).IsTree := by
  obtain ⟨raw,hr,hp⟩ := h
  rw [graph_eq_of_perm hp]
  exact hr.graph_isTree

theorem IsLeafOrder.accepted_iff_graceful {n es} (h : IsLeafOrder (n+1) es) :
    accepted es = true ↔ IsGracefulOrder (graph (n+1) es) (Equiv.refl _) := by
  obtain ⟨raw,hr,hp⟩ := h
  rw [accepted_perm hp, graph_eq_of_perm hp]
  exact hr.accepted_iff_graceful

def missingLengths (n hole : Nat) (es : Order) : Finset Nat :=
  Finset.Icc 1 n \ (lengths (shifted hole es)).toFinset

theorem shifted_lengths_length {n es} (h : IsLeafOrder n es) (hole : Nat) :
    (lengths (shifted hole es)).length = n - 1 := by
  have hc := h.edge_count
  simp only [lengths, shifted, List.length_map]
  omega

theorem shifted_lengths_subset {n es} (h : IsLeafOrder n es) (hole : Nat) :
    (lengths (shifted hole es)).toFinset ⊆ Finset.Icc 1 n := by
  intro d hd
  obtain ⟨e,he,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hd)
  obtain ⟨old,ho,rfl⟩ := List.mem_map.mp he
  have hlo := (shift_lt_iff hole old.1 old.2).mpr (h.oriented old ho)
  have hhi := shift_bound (hole := hole) (h.bounded old ho).2
  simp only [Finset.mem_Icc]
  dsimp [shiftEdge]
  omega

theorem shifted_lengths_card_iff {n es} (h : IsLeafOrder n es) (hole : Nat) :
    (lengths (shifted hole es)).toFinset.card = n - 1 ↔
      (lengths (shifted hole es)).Nodup := by
  have hc : (lengths (shifted hole es)).toFinset.card =
      (lengths (shifted hole es)).length ↔ (lengths (shifted hole es)).Nodup :=
    Multiset.toFinset_card_eq_card_iff_nodup
  simpa only [shifted_lengths_length h hole] using hc

/-- The Python singleton unpack is justified whenever its size test passes. -/
theorem missingLengths_singleton {n es} (h : IsLeafOrder n es) (hole : Nat)
    (hd : (lengths (shifted hole es)).Nodup) :
    ∃ missing, missingLengths n hole es = {missing} := by
  apply Finset.card_eq_one.mp
  rw [missingLengths, Finset.card_sdiff_of_subset (shifted_lengths_subset h hole),
    Nat.card_Icc, List.toFinset_card_of_nodup hd, shifted_lengths_length h hole]
  have hn := h.edge_count
  omega

theorem parent_distance_iff (hole parent missing : Nat) :
    Nat.dist hole parent = missing ↔ parent + missing = hole ∨ hole + missing = parent := by
  simp only [Nat.dist]
  omega

/-- Exact one-step logical correspondence with Python's distinct-length size
check, singleton missing distance, and the two candidate parent positions.
The parent bound and parent/hole distinction are explicit hypotheses. -/
theorem python_step_iff {n es hole parent} (h : IsLeafOrder n es)
    (hh : hole ≤ n) (hp : parent ≤ n) (hne : parent ≠ hole) :
    accepted (sorted (insert es hole parent)) = true ↔
      ∃ missing, (lengths (shifted hole es)).toFinset.card = n-1 ∧
        missingLengths n hole es = {missing} ∧
        (parent + missing = hole ∨ hole + missing = parent) := by
  rw [accepted_sorted, accepted_insert_iff]
  constructor
  · rintro ⟨hd,hn⟩
    obtain ⟨missing,hm⟩ := missingLengths_singleton h hole hd
    refine ⟨missing, (shifted_lengths_card_iff h hole).mpr hd, hm, ?_⟩
    apply (parent_distance_iff hole parent missing).mp
    have hb : 1 ≤ Nat.dist hole parent ∧ Nat.dist hole parent ≤ n := by
      simp only [Nat.dist]
      omega
    have hmem : Nat.dist hole parent ∈ missingLengths n hole es := by
      simp only [missingLengths, Finset.mem_sdiff, Finset.mem_Icc, List.mem_toFinset]
      exact ⟨hb,hn⟩
    simpa only [hm, Finset.mem_singleton] using hmem
  · rintro ⟨missing,hcard,hm,hparent⟩
    refine ⟨(shifted_lengths_card_iff h hole).mp hcard, ?_⟩
    have hd := (parent_distance_iff hole parent missing).mpr hparent
    have hmem : missing ∈ missingLengths n hole es := by simp [hm]
    have hn := (Finset.mem_sdiff.mp hmem).2
    simpa only [hd, List.mem_toFinset] using hn

#print axioms missingLengths_singleton
#print axioms python_step_iff
end ExactPath.LeafInsertion
