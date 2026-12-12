import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic

/-! Integer adjacent-piece transfers. A boundary potential is the exact change
of the prefix ending at that boundary, rather than a cumulative error bound. -/
namespace ExactPath.SparseSizeCorrection
open scoped BigOperators

/-- A potential at boundary `k` transfers that many units into the prefix
`[0,k)`. The difference is the change of both band widths of piece `k`. -/
def widthChange (c : ℕ → ℤ) (k : ℕ) : ℤ := c (k+1)-c k

theorem prefix_widthChange (c : ℕ → ℤ) (k : ℕ) :
    ∑ i ∈ Finset.range k, widthChange c i = c k-c 0 := by
  induction k with
  | zero => simp
  | succ k ih => rw [Finset.sum_range_succ, ih]; unfold widthChange; ring

theorem total_widthChange (c : ℕ → ℤ) (q : ℕ) (h0 : c 0=0) (hq : c q=0) :
    ∑ i ∈ Finset.range q, widthChange c i = 0 := by
  rw [prefix_widthChange,h0,hq]; rfl

theorem abs_widthChange_le (c : ℕ → ℤ) (D : ℤ)
    (hc : ∀ k, |c k| ≤ D) (k : ℕ) : |widthChange c k| ≤ 2*D := by
  exact (abs_sub _ _).trans (by linarith [hc (k+1),hc k])

/-- No selected adjacent boundary touches this piece, so its widths do not change. -/
theorem widthChange_eq_zero (c : ℕ → ℤ) (k : ℕ)
    (hleft : c k=0) (hright : c (k+1)=0) : widthChange c k=0 := by
  simp [widthChange,hleft,hright]

/-- An integer support, independent of whether a selected transfer is zero. -/
def affectedPieces (S : Finset ℕ) : Finset ℕ := S ∪ S.image (fun k => k-1)

theorem affectedPieces_card (S : Finset ℕ) : (affectedPieces S).card ≤ 2*S.card := by
  exact (Finset.card_union_le _ _).trans (by
    have := Finset.card_image_le (s := S) (f := fun k => k-1)
    omega)

theorem widthChange_support (c : ℕ → ℤ) (S : Finset ℕ)
    (hc : ∀ k, c k ≠ 0 → k ∈ S) (k : ℕ) (hk : widthChange c k ≠ 0) :
    k ∈ affectedPieces S := by
  by_cases h : c k=0
  · have hnext : c (k+1) ≠ 0 := by simpa [widthChange,h] using hk
    exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨k+1,hc _ hnext,by omega⟩)
  · exact Finset.mem_union_left _ (hc _ h)

theorem changed_piece_card_le (c : ℕ → ℤ) (S : Finset ℕ) (q : ℕ)
    (hc : ∀ k, c k ≠ 0 → k ∈ S) :
    ((Finset.range q).filter (fun k => widthChange c k ≠ 0)).card ≤ 2*S.card := by
  apply (Finset.card_le_card ?_).trans (affectedPieces_card S)
  intro k hk
  exact widthChange_support c S hc k (Finset.mem_filter.mp hk).2

/-- A suffix vacancy contains both widths of every piece in the suffix. -/
def suffixChange (c : ℕ → ℤ) (q k : ℕ) : ℤ :=
  2*((∑ i ∈ Finset.range q, widthChange c i) -
    ∑ i ∈ Finset.range k, widthChange c i)

theorem suffixChange_eq (c : ℕ → ℤ) (q k : ℕ) (hq : c q=0) :
    suffixChange c q k = -2*c k := by
  simp only [suffixChange,prefix_widthChange,hq]; ring

theorem suffixChange_abs_le (c : ℕ → ℤ) (q k : ℕ) (D : ℤ)
    (hq : c q=0) (hc : |c k|≤D) : |suffixChange c q k| ≤ 2*D := by
  rw [suffixChange_eq c q k hq,abs_mul]
  norm_num
  linarith

/-- Mirrored physical blocks have opposite prefix changes on the return half. -/
def blockStartChange (c : ℕ → ℤ) (q j : ℕ) : ℤ :=
  if j ≤ q then c j else -c (2*q-j)

theorem blockStartChange_abs_le (c : ℕ → ℤ) (q j : ℕ) (D : ℤ)
    (hc : ∀ k, |c k|≤D) : |blockStartChange c q j| ≤ D := by
  unfold blockStartChange
  split
  · exact hc _
  · simpa using hc (2*q-j)

/-- Each selected depth boundary can affect at most two physical starts. -/
def affectedStarts (S : Finset ℕ) (q : ℕ) : Finset ℕ :=
  S ∪ S.image (fun k => 2*q-k)

theorem affectedStarts_card (S : Finset ℕ) (q : ℕ) :
    (affectedStarts S q).card ≤ 2*S.card := by
  exact (Finset.card_union_le _ _).trans (by
    have := Finset.card_image_le (s := S) (f := fun k => 2*q-k)
    omega)

theorem blockStartChange_support (c : ℕ → ℤ) (S : Finset ℕ) (q j : ℕ)
    (hc : ∀ k, c k ≠ 0 → k ∈ S) (hj : j ≤ 2*q)
    (h : blockStartChange c q j ≠ 0) : j ∈ affectedStarts S q := by
  unfold blockStartChange at h
  split at h
  · exact Finset.mem_union_left _ (hc _ h)
  · apply Finset.mem_union_right _
    exact Finset.mem_image.mpr ⟨2*q-j,hc _ (neg_ne_zero.mp h),by omega⟩

end ExactPath.SparseSizeCorrection
