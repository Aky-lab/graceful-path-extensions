import ExactPath.LeafInsertionPermutation

namespace ExactPath.LeafInsertion

def lengths (es : Order) : List Nat := es.map (fun e => e.2 - e.1)

theorem accepted_iff_nodup_lengths (es : Order) :
    accepted es = true ↔ (lengths es).Nodup := by
  simp only [accepted, decide_eq_true_eq, lengths, List.nodup_iff_injective_getElem,
    List.getElem_map, Function.Injective, lengthAt, List.get_eq_getElem]
  constructor
  · intro h i j hij
    apply Fin.ext
    have heq := h (a₁ := ⟨i.val, by simpa using i.isLt⟩)
      (a₂ := ⟨j.val, by simpa using j.isLt⟩) hij
    have hval := congrArg Fin.val heq
    exact hval
  · intro h i j hij
    apply Fin.ext
    have heq := h (a₁ := ⟨i.val, by simpa using i.isLt⟩)
      (a₂ := ⟨j.val, by simpa using j.isLt⟩) hij
    have hval := congrArg Fin.val heq
    exact hval

theorem accepted_perm {es fs : Order} (h : es.Perm fs) :
    accepted es = true ↔ accepted fs = true := by
  rw [accepted_iff_nodup_lengths, accepted_iff_nodup_lengths]
  exact (h.map _).nodup_iff

/-- The full collision test is exactly the Python split test: the shifted
old lengths have no collision, and the new parent distance is missing. -/
theorem accepted_insert_iff (es : Order) (hole parent : Nat) :
    accepted (insert es hole parent) = true ↔
      (lengths (shifted hole es)).Nodup ∧
      Nat.dist hole parent ∉ lengths (shifted hole es) := by
  rw [accepted_iff_nodup_lengths]
  simp only [lengths, insert, List.map_cons, List.nodup_cons, orient]
  rw [← Nat.dist_eq_max_sub_min]
  exact and_comm

/-- Sorting by the Python lexicographic edge key. The semantic statements
below require only its proved permutation property. -/
def sorted (es : Order) : Order :=
  es.mergeSort (fun a b => decide (a.1 < b.1 ∨ (a.1 = b.1 ∧ a.2 ≤ b.2)))

theorem sorted_perm (es : Order) : (sorted es).Perm es := List.mergeSort_perm _ _

theorem accepted_sorted (es : Order) : accepted (sorted es) = true ↔ accepted es = true :=
  accepted_perm (sorted_perm es)

theorem Reachable.sorted_graceful_tree {n es} (h : Reachable (n+1) es) :
    (graph (n+1) (sorted es)).IsTree ∧
      IsGracefulOrder (graph (n+1) (sorted es)) (Equiv.refl _) :=
  h.perm_graceful_tree (sorted_perm es).symm

#print axioms accepted_insert_iff
#print axioms Reachable.sorted_graceful_tree
end ExactPath.LeafInsertion
