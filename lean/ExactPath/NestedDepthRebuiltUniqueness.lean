import ExactPath.FiniteReportGraphCertificates
import ExactPath.NestedDepthRebuiltKeyData
import Mathlib.Data.List.Chain

/-! Linear adjacent-key certificates for uniqueness of named-vector inventories.
The direction used here needs no injectivity theorem for the key encoding:
repeating a vector necessarily repeats its key. -/
namespace ExactPath.NestedDepth.Reconstructed
open FiniteReport

theorem increasingKeys_eq_true_iff (xs : List Nat) :
    increasingKeys xs = true ↔ xs.IsChain (· < ·) := by
  induction xs with
  | nil => simp [increasingKeys]
  | cons a xs ih =>
    cases xs with
    | nil => simp [increasingKeys]
    | cons b xs =>
      simp only [increasingKeys, Bool.and_eq_true, decide_eq_true_eq,
        List.isChain_cons_cons, ih]

/-- Sorting preserves every key occurrence. A strict adjacent chain therefore
rules out duplicate vectors without requiring encoding injectivity. -/
theorem nodup_of_sorted_key_isChain (rs : List (List Nat))
    (h : (sort (· ≤ ·) (rs.map vectorKey)).IsChain (· < ·)) : rs.Nodup := by
  apply List.Nodup.of_map vectorKey
  exact (sort_perm (· ≤ ·) (rs.map vectorKey)).nodup_iff.mp h.pairwise.nodup

/-- Direct Boolean-certificate version of the generic uniqueness bridge. -/
theorem nodup_of_sorted_key_check (rs : List (List Nat))
    (h : increasingKeys (sort (· ≤ ·) (rs.map vectorKey)) = true) : rs.Nodup :=
  nodup_of_sorted_key_isChain rs ((increasingKeys_eq_true_iff _).mp h)

/-- A separately stored sorted key inventory can be certified by one list
equality and a linear sequence of adjacent comparisons. -/
theorem nodup_of_key_inventory (rs : List (List Nat)) (keys : List Nat)
    (heq : sort (· ≤ ·) (rs.map vectorKey) = keys)
    (hchain : increasingKeys keys = true) : rs.Nodup := by
  apply nodup_of_sorted_key_check rs
  rw [heq]
  exact hchain

#print axioms nodup_of_key_inventory
end ExactPath.NestedDepth.Reconstructed
