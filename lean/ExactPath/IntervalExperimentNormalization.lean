import ExactPath.IntervalExperimentReachability
import Mathlib.Data.List.Lex

namespace ExactPath.IntervalExperiment
set_option maxHeartbeats 0

@[simp] theorem lexLE_edge (a b : Edge) : lexLE a b = true ↔ a ≤ b := by
  simp [lexLE, compare_le_iff_le]

@[simp] theorem sortEdges_eq (es : Order) : sortEdges es = es.insertionSort (· ≤ ·) := by
  simp [sortEdges]

@[simp] theorem sortEdges_length (es : Order) : (sortEdges es).length = es.length := by
  rw [sortEdges_eq]
  exact (List.perm_insertionSort (· ≤ ·) es).length_eq

@[simp] theorem sortEdges_mem (e : Edge) (es : Order) : e ∈ sortEdges es ↔ e ∈ es := by
  rw [sortEdges_eq]
  exact (List.perm_insertionSort (· ≤ ·) es).mem_iff

theorem sortEdges_pairwise (es : Order) : (sortEdges es).Pairwise (· ≤ ·) := by
  rw [sortEdges_eq]
  exact List.pairwise_insertionSort _ _

theorem sortEdges_perm (es : Order) : (sortEdges es).Perm es := by
  rw [sortEdges_eq]
  exact List.perm_insertionSort _ _

theorem sortEdges_eq_of_perm {es fs : Order} (h : es.Perm fs) : sortEdges es = sortEdges fs :=
  ((sortEdges_perm es).trans (h.trans (sortEdges_perm fs).symm)).eq_of_pairwise'
    (sortEdges_pairwise es) (sortEdges_pairwise fs)

@[simp] theorem normalize_length (es : Order) : (normalize es).length = es.length := by
  unfold normalize
  dsimp only
  split <;> simp [reflectEdges]

@[simp] theorem join_length (outer inside : Order) (size : ℕ) (cut : Cut) (flip : Bool) :
    (join outer inside size cut flip).length = outer.length+inside.length+1 := by
  unfold join
  rw [normalize_length]
  cases flip <;> simp [raised, placeInner] <;> omega

/-- Every recursively counted state really has the claimed number of vertices,
with one fewer edges. The index is not an unrelated annotation. -/
theorem Reachable.length {n : ℕ} {es : Order} (h : Reachable n es) :
    0<n ∧ es.length+1=n := by
  induction h with
  | singleton => simp
  | @join n size outer inside cut hs hn _ _ _ flip ihout ihin =>
    rw [join_length]
    omega

end ExactPath.IntervalExperiment
