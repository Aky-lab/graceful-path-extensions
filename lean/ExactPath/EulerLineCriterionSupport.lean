import ExactPath.EulerStateCircuit
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise

/-! Connectivity and degree formulas for the edge-indexed integer line. -/
namespace ExactPath.EulerState
universe u

theorem lineGraph_degree {E : Type u} [Fintype E] (q : E → ℤ) (v : ℤ) :
    (lineGraph q).degree v = multiplicity q v + multiplicity q (v + 1) := by
  classical
  unfold EdgeIndexedGraph.degree EdgeIndexedGraph.incidenceCount lineGraph multiplicity
  rw [Finset.sum_add_distrib]
  congr 1
  · simp [Finset.card_filter, eq_comm]
  · have h : ∀ e, (v = q e - 1) ↔ q e = v + 1 := by intro e; omega
    simp [h, Finset.card_filter]

theorem multiplicity_pos_iff {E : Type u} [Fintype E] (q : E → ℤ) (j : ℤ) :
    0 < multiplicity q j ↔ ∃ e, q e = j := by
  simp [multiplicity, Finset.card_pos, Finset.nonempty_def]

/-- A walk cannot cross a missing line edge. -/
theorem line_walk_cut {E : Type u} {q : E → ℤ} {a z : ℤ} {es : List E}
    (h : (lineGraph q).Walk a es z) (j : ℤ) (hj : ∀ e, q e ≠ j) :
    (a < j ↔ z < j) := by
  induction h with
  | nil => rfl
  | @cons a m z e es ha hw ih =>
    have he := hj e
    have ham : a < j ↔ m < j := by
      rcases ha with ⟨ha, hm⟩ | ⟨ha, hm⟩ <;>
        dsimp [lineGraph] at ha hm <;> omega
    exact ham.trans ih

/-- Every cut between reachable vertices contains an edge instance. -/
theorem line_reachable_crosses {E : Type u} {q : E → ℤ} {a z : ℤ}
    (h : (lineGraph q).Reachable a z) {j : ℤ}
    (hj : (a < j ∧ j ≤ z) ∨ (z < j ∧ j ≤ a)) : ∃ e, q e = j := by
  classical
  by_contra hn
  have hn' : ∀ e, q e ≠ j := by simpa using hn
  obtain ⟨es, hw⟩ := h
  have hc := line_walk_cut hw j hn'
  omega

/-- Occupied consecutive cuts give a walk between their endpoints. -/
theorem line_reachable_of_cuts_up {E : Type u} {q : E → ℤ} (a : ℤ) (n : ℕ)
    (h : ∀ j, a < j → j ≤ a + (n : ℤ) → ∃ e, q e = j) :
    (lineGraph q).Reachable a (a + (n : ℤ)) := by
  induction n generalizing a with
  | zero =>
    refine ⟨[], ?_⟩
    simp only [Int.natCast_zero, add_zero]
    exact .nil _
  | succ n ih =>
    obtain ⟨e, he⟩ := h (a + 1) (by omega) (by omega)
    have hw := ih (a + 1) (by intro j hj hj'; apply h j <;> omega)
    obtain ⟨es, hw⟩ := hw
    refine ⟨e :: es, .cons (m := a + 1) ?_ ?_⟩
    · exact Or.inr ⟨by dsimp [lineGraph]; omega, he.symm⟩
    · convert hw using 1; omega

theorem line_walk_reverse {E : Type u} {q : E → ℤ} {a z : ℤ} {es : List E}
    (h : (lineGraph q).Walk a es z) : (lineGraph q).Walk z es.reverse a := by
  induction h with
  | nil => exact .nil _
  | cons ha hw ih =>
    simpa using ih.append (.cons ha.symm (.nil _))

theorem line_reachable_of_cuts {E : Type u} {q : E → ℤ} (a z : ℤ)
    (h : ∀ j, min a z < j → j ≤ max a z → ∃ e, q e = j) :
    (lineGraph q).Reachable a z := by
  by_cases haz : a ≤ z
  · have hw := line_reachable_of_cuts_up (q := q) a (z - a).toNat (by
      intro j hj hj'; apply h j <;> omega)
    convert hw using 1; omega
  · have hw := line_reachable_of_cuts_up (q := q) z (a - z).toNat (by
      intro j hj hj'; apply h j <;> omega)
    obtain ⟨es, hw⟩ := hw
    refine ⟨es.reverse, ?_⟩
    convert line_walk_reverse hw using 1; omega

theorem line_reachable_iff {E : Type u} (q : E → ℤ) (a z : ℤ) :
    (lineGraph q).Reachable a z ↔
      ∀ j, min a z < j → j ≤ max a z → ∃ e, q e = j := by
  constructor
  · intro h j hj hj'
    apply line_reachable_crosses h
    omega
  · exact line_reachable_of_cuts a z

/-- Consecutive support means that every bin between two occupied bins is occupied. -/
def ConsecutiveBins {E : Type u} (q : E → ℤ) : Prop :=
    ∀ e f j, q e ≤ j → j ≤ q f → ∃ g, q g = j

/-- Connectivity from a prescribed start, with the empty graph included explicitly. -/
theorem line_connected_iff {E : Type u} (q : E → ℤ) (a : ℤ) :
    (∀ e, (lineGraph q).Reachable a (q e) ∧
      (lineGraph q).Reachable a (q e - 1)) ↔
    IsEmpty E ∨ (ConsecutiveBins q ∧ ∃ e, a = q e ∨ a = q e - 1) := by
  classical
  constructor
  · intro h
    by_cases hn : Nonempty E
    · right
      constructor
      · intro e f j hej hjf
        by_cases haj : a < j
        · exact line_reachable_crosses (h f).1 (Or.inl ⟨haj, hjf⟩)
        · exact line_reachable_crosses (h e).2 (Or.inr ⟨by omega, by omega⟩)
      · obtain ⟨e⟩ := hn
        obtain ⟨es, hw⟩ := (h e).1
        cases es with
        | nil =>
          have he := (EdgeIndexedGraph.walk_nil_iff _ _ _).1 hw
          exact ⟨e, Or.inl he.symm⟩
        | cons f fs =>
          obtain ⟨m, ha, _⟩ := (EdgeIndexedGraph.walk_cons_iff _ _ _ _ _).1 hw
          rcases ha with ⟨ha, _⟩ | ⟨ha, _⟩
          · exact ⟨f, Or.inl ha⟩
          · exact ⟨f, Or.inr ha⟩
    · exact Or.inl ⟨fun e => hn ⟨e⟩⟩
  · rintro (hempty | ⟨hc, f, hf⟩) e
    · exact (hempty.false e).elim
    · constructor
      · apply line_reachable_of_cuts
        intro j hj hj'
        by_cases h : q f ≤ q e
        · exact hc f e j (by rcases hf with hf | hf <;> omega) (by rcases hf with hf | hf <;> omega)
        · exact hc e f j (by rcases hf with hf | hf <;> omega) (by rcases hf with hf | hf <;> omega)
      · apply line_reachable_of_cuts
        intro j hj hj'
        by_cases h : q f ≤ q e
        · exact hc f e j (by rcases hf with hf | hf <;> omega) (by rcases hf with hf | hf <;> omega)
        · exact hc e f j (by rcases hf with hf | hf <;> omega) (by rcases hf with hf | hf <;> omega)

end ExactPath.EulerState
