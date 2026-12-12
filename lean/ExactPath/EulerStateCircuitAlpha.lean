import ExactPath.EulerStateCircuit
import Mathlib.Data.Fintype.BigOperators

/-!
# Positive even request counts on every folded core rank

This is a numeric corollary.  No actual graph labeling or insertion bridge is
assumed or asserted here.  Parent ranks are all of `Fin n`; the cut is `h`.
-/

namespace ExactPath.EulerState
universe u

/-- Original ranks are reflected across the cut on its high side. -/
def foldRank {n : ℕ} (h : ℕ) (p : Fin n) : ℤ :=
  if p.val < h then (p.val : ℤ) else 2 * (h : ℤ) - 1 - p.val

/-- The smallest folded rank among all original ranks. -/
def foldedLow (n h : ℕ) : ℤ := min 0 (2 * (h : ℤ) - n)

lemma foldRank_bounds {n h : ℕ} (_hh : h ≤ n) (p : Fin n) :
    foldedLow n h ≤ foldRank h p ∧ foldRank h p ≤ (h : ℤ) - 1 := by
  have hp := p.isLt
  have h₁ : foldedLow n h ≤ 0 := min_le_left _ _
  have h₂ : foldedLow n h ≤ 2 * (h : ℤ) - n := min_le_right _ _
  unfold foldRank
  split_ifs <;> omega

lemma foldRank_surjective {n h : ℕ} (hh : h ≤ n) (x : ℤ)
    (hlo : foldedLow n h ≤ x) (hhi : x ≤ (h : ℤ) - 1) :
    ∃ p : Fin n, foldRank h p = x := by
  by_cases hx : 0 ≤ x
  · have hxn : x.toNat < n := by omega
    refine ⟨⟨x.toNat, hxn⟩, ?_⟩
    have hcut : x.toNat < h := by omega
    simp [foldRank, hcut, Int.toNat_of_nonneg hx]
  · have hxmin : 2 * (h : ℤ) - n ≤ x := by
      unfold foldedLow at hlo
      omega
    let y : ℤ := 2 * (h : ℤ) - 1 - x
    have hy : 0 ≤ y := by dsimp [y]; omega
    have hyn : y.toNat < n := by dsimp [y]; omega
    have hyh : ¬y.toNat < h := by dsimp [y]; omega
    refine ⟨⟨y.toNat, hyn⟩, ?_⟩
    simp only [foldRank, hyh, if_false]
    rw [Int.toNat_of_nonneg hy]
    dsimp [y]
    omega

lemma bin_mono {b l₀ x y : ℤ} (hb : 0 < b) (hxy : x ≤ y) :
    bin b l₀ x ≤ bin b l₀ y := by
  have hx := (Int.ediv_eq_iff_of_pos hb).1 (rfl : (x - l₀) / b = bin b l₀ x)
  have hy := (Int.ediv_eq_iff_of_pos hb).1 (rfl : (y - l₀) / b = bin b l₀ y)
  by_contra h
  have hq : bin b l₀ y + 1 ≤ bin b l₀ x := by omega
  dsimp [bin] at hq
  nlinarith

/-- Euclidean-floor binning maps an integer interval onto its full bin interval. -/
lemma bin_interval_surjective {b l₀ lo hi : ℤ} (hb : 0 < b) (hlh : lo ≤ hi)
    (j : ℤ) (hlo : bin b l₀ lo ≤ j) (hhi : j ≤ bin b l₀ hi) :
    ∃ x, lo ≤ x ∧ x ≤ hi ∧ bin b l₀ x = j := by
  dsimp [bin] at hlo hhi
  have hl := (Int.ediv_eq_iff_of_pos hb).1 (rfl : (lo - l₀) / b = bin b l₀ lo)
  have hh := (Int.ediv_eq_iff_of_pos hb).1 (rfl : (hi - l₀) / b = bin b l₀ hi)
  refine ⟨max lo (l₀ + j * b), le_max_left _ _, ?_, ?_⟩
  · apply max_le hlh
    nlinarith
  · apply (Int.ediv_eq_iff_of_pos hb).2
    constructor
    · have := le_max_right lo (l₀ + j * b)
      omega
    · apply (sub_lt_iff_lt_add).2
      apply max_lt
      · nlinarith
      · omega

/-- Multiplicity after distributing requests over parent IDs, preserving every
request's within-parent index. -/
lemma multiplicity_sigma {P : Type u} [Fintype P] (q : P → ℤ) (count : P → ℕ) (j : ℤ) :
    multiplicity (fun i : Σ p, Fin (count p) => q i.1) j =
      ∑ p : {p : P // q p = j}, count p.val := by
  classical
  let equiv : {i : Σ p, Fin (count p) // q i.1 = j} ≃
      (Σ p : {p : P // q p = j}, Fin (count p.val)) :=
    { toFun i := ⟨⟨i.val.1, i.property⟩, i.val.2⟩
      invFun i := ⟨⟨i.1.val, i.2⟩, i.1.property⟩
      left_inv i := by cases i; rfl
      right_inv i := by cases i; rfl }
  unfold multiplicity
  rw [← Fintype.card_subtype, Fintype.card_congr equiv, Fintype.card_sigma]
  simp

lemma multiplicity_sigma_even {P : Type u} [Fintype P] (q : P → ℤ)
    (count : P → ℕ) (heven : ∀ p, Even (count p)) (j : ℤ) :
    Even (multiplicity (fun i : Σ p, Fin (count p) => q i.1) j) := by
  classical
  rw [multiplicity_sigma]
  have hsum : ∀ s : Finset {p : P // q p = j}, Even (∑ p ∈ s, count p.val) := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp
    | @insert p s hp ih =>
      rw [Finset.sum_insert hp]
      exact (heven p.val).add ih
  exact hsum Finset.univ

end ExactPath.EulerState

namespace ExactPath.EulerState

/-- The maximal folded rank occupies bin one in an alpha-core initial state. -/
lemma alpha_top_bin {b : ℤ} (hb : 0 < b) (h : ℤ) :
    bin b (h - 2 * b) (h - 1) = 1 := by
  apply (Int.ediv_eq_iff_of_pos hb).2
  constructor <;> omega

/-- Positive even request counts at every original rank give a complete closed
numeric insertion history.  Each request is the pair of its original rank and
its within-parent index.  Thus this theorem neither merges parallel requests
nor assumes an Euler-existence provider.

This is the numeric part of the alpha-core corollary: actual alpha labelings
and graph insertions must still be connected to this state model separately. -/
theorem alpha_positive_even_complete_history {n h : ℕ} (hn : 0 < n) (hh : h ≤ n)
    {b : ℤ} (hb : 0 < b) (count : Fin n → ℕ)
    (hpositive : ∀ p, 0 < count p) (heven : ∀ p, Even (count p)) :
    ∃ is, IsCompleteHistory b
      (fun i : Σ p : Fin n, Fin (count p) => foldRank h i.1)
      ((h : ℤ) - 2 * b) is ((h : ℤ) - 2 * b) := by
  let lo : ℤ := foldedLow n h
  let l₀ : ℤ := (h : ℤ) - 2 * b
  let first : ℤ := bin b l₀ lo
  let a : ℤ := first - 1
  let bins : ℕ := (2 - first).toNat
  have hlohi : lo ≤ (h : ℤ) - 1 := by
    dsimp [lo, foldedLow]
    omega
  have htop : bin b l₀ ((h : ℤ) - 1) = 1 := alpha_top_bin hb h
  have hfirst : first ≤ 1 := by
    have hm := bin_mono (l₀ := l₀) hb hlohi
    simpa only [htop] using hm
  have hspan : a + (bins : ℤ) = 1 := by
    dsimp [a, bins]
    omega
  have hrequest : ∀ j : ℤ, first ≤ j → j ≤ 1 →
      ∃ i : Σ p : Fin n, Fin (count p), bin b l₀ (foldRank h i.1) = j := by
    intro j hjlo hjhi
    obtain ⟨x, hxlo, hxhi, hxbin⟩ := bin_interval_surjective hb hlohi j hjlo
      (by simpa [htop] using hjhi)
    obtain ⟨p, hp⟩ := foldRank_surjective hh x hxlo hxhi
    exact ⟨⟨p, ⟨0, hpositive p⟩⟩, by simpa [hp] using hxbin⟩
  apply exists_complete_history_of_even_interval hb l₀
    (fun i : Σ p : Fin n, Fin (count p) => foldRank h i.1) bins a
  · intro i
    have hx := foldRank_bounds hh i.1
    have hlow := bin_mono (l₀ := l₀) hb hx.1
    have hhigh := bin_mono (l₀ := l₀) hb hx.2
    rw [htop] at hhigh
    change a < bin b l₀ (foldRank h i.1) ∧ bin b l₀ (foldRank h i.1) ≤ a + bins
    change first ≤ bin b l₀ (foldRank h i.1) at hlow
    dsimp [a] at *
    omega
  · intro k
    have hk := k.isLt
    have hjlo : first ≤ a + (k.val : ℤ) + 1 := by dsimp [a]; omega
    have hjhi : a + (k.val : ℤ) + 1 ≤ 1 := by omega
    obtain ⟨i, hi⟩ := hrequest (a + (k.val : ℤ) + 1) hjlo hjhi
    apply Finset.card_pos.2
    exact ⟨i, by simpa using hi⟩
  · intro k
    exact multiplicity_sigma_even (fun p : Fin n => bin b l₀ (foldRank h p))
      count heven (a + (k.val : ℤ) + 1)
  · obtain ⟨i, hi⟩ := hrequest 1 hfirst (by omega)
    exact ⟨i, Or.inr hi⟩

end ExactPath.EulerState
