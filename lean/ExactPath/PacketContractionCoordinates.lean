import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic

namespace ExactPath.PacketContraction
open scoped BigOperators

/-- The number of vertices in all packets strictly preceding `i`. -/
def packetPrefix {k : ℕ} (w : Fin k → ℕ) (i : Fin k) : ℕ :=
  ∑ j ∈ Finset.univ.filter (fun j : Fin k => j < i), w j

theorem coordinate_eq_prefix {k : ℕ} (w : Fin k → ℕ) (i : Fin k)
    (x : Fin (w i)) :
    (finSigmaFinEquiv ⟨i, x⟩).val = packetPrefix w i + x.val := by
  rw [finSigmaFinEquiv_apply]
  congr 1
  unfold packetPrefix
  apply Finset.sum_bij (fun j _ => Fin.castLE i.isLt.le j)
  · intro j hj
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact j.isLt
  · intro j hj l hl heq
    exact Fin.ext (congrArg (fun a : Fin k => a.val) heq)
  · intro j hj
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
    exact ⟨⟨j.val, hj⟩, Finset.mem_univ _, rfl⟩
  · intros; rfl

theorem packetPrefix_gap {k : ℕ} (w : Fin k → ℕ) {i j : Fin k} (h : i < j) :
    packetPrefix w i + w i ≤ packetPrefix w j := by
  classical
  have hi : i ∉ Finset.univ.filter (fun a : Fin k => a < i) := by simp
  have hs : insert i (Finset.univ.filter (fun a : Fin k => a < i)) ⊆
      Finset.univ.filter (fun a : Fin k => a < j) := by
    intro a ha
    simp only [Finset.mem_insert, Finset.mem_filter, Finset.mem_univ, true_and] at *
    rcases ha with rfl | ha
    · exact h
    · exact lt_trans ha h
  have hh := Finset.sum_le_sum_of_subset (f := w) hs
  simpa [Finset.sum_insert hi, packetPrefix, Nat.add_comm] using hh

theorem packetPrefix_next {k : ℕ} (w : Fin k → ℕ) {i j : Fin k}
    (h : j.val = i.val + 1) : packetPrefix w j = packetPrefix w i + w i := by
  classical
  have hs : Finset.univ.filter (fun a : Fin k => a < j) =
      insert i (Finset.univ.filter (fun a : Fin k => a < i)) := by
    ext a
    simp only [Finset.mem_insert, Finset.mem_filter, Finset.mem_univ, true_and,
      Fin.lt_def, Fin.ext_iff]
    omega
  simp only [packetPrefix, hs]
  rw [Finset.sum_insert (by simp)]
  omega

theorem packetPrefix_last {k : ℕ} (w : Fin k → ℕ) {i : Fin k}
    (h : i.val + 1 = k) : (∑ a, w a) = packetPrefix w i + w i := by
  classical
  have hs : (Finset.univ : Finset (Fin k)) =
      insert i (Finset.univ.filter (fun a : Fin k => a < i)) := by
    ext a
    simp only [Finset.mem_insert, Finset.mem_filter, Finset.mem_univ, true_and,
      Fin.lt_def, Fin.ext_iff, true_iff]
    have := a.isLt
    omega
  calc
    (∑ a, w a) = ∑ a ∈ insert i (Finset.univ.filter (fun a : Fin k => a < i)), w a :=
      congrArg (fun s : Finset (Fin k) => ∑ a ∈ s, w a) hs
    _ = packetPrefix w i + w i := by rw [Finset.sum_insert (by simp)]; simp [packetPrefix, Nat.add_comm]

theorem packetPrefix_zero {k : ℕ} (w : Fin k → ℕ) {i : Fin k}
    (h : i.val = 0) : packetPrefix w i = 0 := by
  unfold packetPrefix
  have hs : Finset.univ.filter (fun a : Fin k => a < i) = ∅ := by
    ext a
    simp [Fin.lt_def, h]
  rw [hs, Finset.sum_empty]

/-- The first flattened coordinate is exactly the first vertex of the first packet. -/
theorem coordinate_zero_iff {k : ℕ} (w : Fin k → ℕ) (hw : ∀ i, 0 < w i)
    (i : Fin k) (x : Fin (w i)) :
    (finSigmaFinEquiv ⟨i, x⟩).val = 0 ↔ i.val = 0 ∧ x.val = 0 := by
  rw [coordinate_eq_prefix]
  constructor
  · intro h
    have hi : i.val = 0 := by
      by_contra hn
      let j : Fin k := ⟨0, by have := i.isLt; omega⟩
      have hg := packetPrefix_gap w (i := j) (j := i) (by change 0 < i.val; omega)
      have hp := hw j
      omega
    exact ⟨hi, by omega⟩
  · rintro ⟨hi, hx⟩
    rw [packetPrefix_zero w hi, hx]

/-- The last flattened coordinate is exactly the last vertex of the last packet. -/
theorem coordinate_last_iff {k : ℕ} (w : Fin k → ℕ) (hw : ∀ i, 0 < w i)
    (i : Fin k) (x : Fin (w i)) :
    (finSigmaFinEquiv ⟨i, x⟩).val + 1 = ∑ a, w a ↔
      i.val + 1 = k ∧ x.val + 1 = w i := by
  rw [coordinate_eq_prefix]
  constructor
  · intro h
    have hi : i.val + 1 = k := by
      by_contra hn
      let j : Fin k := ⟨i.val + 1, by have := i.isLt; omega⟩
      let y : Fin (w j) := ⟨0, hw j⟩
      have hb := (finSigmaFinEquiv ⟨j, y⟩).isLt
      rw [coordinate_eq_prefix] at hb
      have hg := packetPrefix_gap w (i := i) (j := j) (by change i.val < i.val + 1; omega)
      have hx := x.isLt
      dsimp [y] at hb
      omega
    have ht := packetPrefix_last w hi
    exact ⟨hi, by omega⟩
  · rintro ⟨hi, hx⟩
    rw [packetPrefix_last w hi]
    omega

/-- Consecutive flattened coordinates are internal successors or consecutive packet boundaries. -/
theorem coordinate_succ_iff {k : ℕ} (w : Fin k → ℕ) (hw : ∀ i, 0 < w i)
    (i j : Fin k) (x : Fin (w i)) (y : Fin (w j)) :
    (finSigmaFinEquiv ⟨i, x⟩).val + 1 = (finSigmaFinEquiv ⟨j, y⟩).val ↔
      (i = j ∧ x.val + 1 = y.val) ∨
      (j.val = i.val + 1 ∧ x.val + 1 = w i ∧ y.val = 0) := by
  rw [coordinate_eq_prefix, coordinate_eq_prefix]
  have hx := x.isLt
  have hy := y.isLt
  constructor
  · intro h
    by_cases he : i = j
    · left
      refine ⟨he, ?_⟩
      subst j
      omega
    · right
      have hij : i < j := by
        by_contra hn
        have hji : j < i := by
          have hv : i.val ≠ j.val := by intro hh; exact he (Fin.ext hh)
          change j.val < i.val
          simp only [Fin.lt_def] at hn
          omega
        have hg := packetPrefix_gap w hji
        omega
      have hn : j.val = i.val + 1 := by
        by_contra hn
        let m : Fin k := ⟨i.val + 1, by have := j.isLt; change i.val < j.val at hij; omega⟩
        have hm : m < j := by change i.val + 1 < j.val; change i.val < j.val at hij; omega
        have hg := packetPrefix_gap w hm
        have hs := packetPrefix_next w (i := i) (j := m) rfl
        have hp := hw m
        omega
      have hs := packetPrefix_next w hn
      exact ⟨hn, by omega, by omega⟩
  · rintro (⟨rfl, h⟩ | ⟨hn, hx', hy'⟩)
    · omega
    · rw [packetPrefix_next w hn]
      omega

end ExactPath.PacketContraction
