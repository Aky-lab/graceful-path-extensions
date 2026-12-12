import ExactPath.LeafInsertionConnectivity

namespace ExactPath.LeafInsertion

def Bounded (n : Nat) (es : Order) : Prop :=
  ∀ e, e ∈ es → e.1 < n ∧ e.2 < n

theorem bounded_insert {n hole parent : Nat} {es : Order}
    (hb : Bounded n es) (hh : hole ≤ n) (hp : parent ≤ n) :
    Bounded (n+1) (insert es hole parent) := by
  intro e he
  rcases List.mem_cons.mp he with he | he
  · subst e
    dsimp [orient]
    omega
  · obtain ⟨old, ho, rfl⟩ := List.mem_map.mp he
    exact ⟨shift_bound (hb old ho).1, shift_bound (hb old ho).2⟩

theorem LeafHistory.bounded {n es} (h : LeafHistory n es) : Bounded n es := by
  induction h with
  | singleton => intro e he; cases he
  | step _ hh hp _ ih => exact bounded_insert ih hh hp

theorem LeafHistory.edge_count {n es} (h : LeafHistory n es) : es.length + 1 = n := by
  induction h with
  | singleton => rfl
  | step _ _ _ _ ih => simp only [insert, shifted, List.length_cons, List.length_map, ih]

#print axioms LeafHistory.bounded
#print axioms LeafHistory.edge_count
end ExactPath.LeafInsertion
