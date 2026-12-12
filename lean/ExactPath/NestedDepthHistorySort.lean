import ExactPath.FiniteReportGraphCertificates
import Mathlib.Data.List.Sort

/-! Correctness of the report's fuelled merge sort on its finite input range.
The fuel bound is deliberately linear; all report lists have at most12 items. -/
namespace ExactPath.NestedDepth
open FiniteReport
set_option maxHeartbeats 0

theorem mergeFuel_eq_merge {α : Type} (le : α → α → Bool) (k : ℕ)
    (xs ys : List α) (h : xs.length+ys.length≤k) :
    mergeFuel le k xs ys=List.merge xs ys le := by
  induction k generalizing xs ys with
  | zero =>
    have hx : xs=[] := List.eq_nil_of_length_eq_zero (by omega)
    have hy : ys=[] := List.eq_nil_of_length_eq_zero (by omega)
    subst xs; subst ys; simp [mergeFuel,List.merge]
  | succ k ih =>
    cases xs with
    | nil => simp [mergeFuel]
    | cons x xs =>
      cases ys with
      | nil => simp [mergeFuel]
      | cons y ys =>
        simp only [mergeFuel,List.merge]
        split <;> congr 1
        · exact ih xs (y::ys) (by simp only [List.length_cons] at *; omega)
        · exact ih (x::xs) ys (by simp only [List.length_cons] at *; omega)

private theorem short_pairwise (xs : List ℕ) (h : xs.length<2) :
    xs.Pairwise (·≤·) := by
  cases xs with
  | nil => simp
  | cons x xs =>
    have hx : xs=[] := List.eq_nil_of_length_eq_zero (by simp only [List.length_cons] at h; omega)
    subst xs; simp

theorem sortFuel_pairwise (k : ℕ) (xs : List ℕ) (h : xs.length≤k+1) :
    (sortFuel (·≤·) k xs).Pairwise (·≤·) := by
  induction k generalizing xs with
  | zero => exact short_pairwise xs (by omega)
  | succ k ih =>
    simp only [sortFuel]
    split
    · exact short_pairwise xs (by assumption)
    · rename_i hlong
      rw [mergeFuel_eq_merge _ _ _ _ (by omega)]
      apply List.Pairwise.merge
      · apply ih
        simp only [List.length_take]
        omega
      · apply ih
        simp only [List.length_drop]
        omega

theorem sort_pairwise (xs : List ℕ) (h : xs.length≤33) :
    (sort (·≤·) xs).Pairwise (·≤·) := sortFuel_pairwise 32 xs h

/-- Any permutation of a strictly increasing palette is sorted to that palette.
This closes the reverse implication of the concrete deletion checker. -/
theorem sort_eq_range_of_perm {xs : List ℕ} {a n : ℕ}
    (hp : xs.Perm (List.range' a n)) (hn : n≤33) :
    sort (·≤·) xs=List.range' a n := by
  apply ((sort_perm (·≤·) xs).trans hp).eq_of_pairwise' (r := (· ≤ ·))
  · apply sort_pairwise
    simpa only [hp.length_eq,List.length_range'] using hn
  · exact List.pairwise_le_range' (s:=a) (n:=n)

end ExactPath.NestedDepth

namespace ExactPath.NestedDepth
open FiniteReport

/-- The report's concrete equality check is equivalent to the actual palette
multiset, throughout every list size used by the twelve-vertex experiment. -/
theorem sorted_palette_iff {xs : List ℕ} {n : ℕ} (hn : n≤33) :
    sort (·≤·) xs=List.range' 1 n ↔ xs.Perm (List.range' 1 n) := by
  constructor
  · intro h
    exact (sort_perm (·≤·) xs).symm.trans (List.Perm.of_eq h)
  · exact fun h => sort_eq_range_of_perm h hn

end ExactPath.NestedDepth
