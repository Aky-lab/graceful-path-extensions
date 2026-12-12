import ExactPath.ClassIndexChainOptionalExteriors
import Mathlib.Analysis.SpecialFunctions.Pow.Real

namespace ExactPath

/-- Reflect an entry index successively in the prescribed half-widths. -/
def valleyTransfer (h : ℕ → ℝ) (x : ℝ) : ℕ → ℝ
  | 0 => x
  | n+1 => h n - valleyTransfer h x n

@[simp] theorem valleyTransfer_zero (h : ℕ → ℝ) (x : ℝ) :
    valleyTransfer h x 0 = x := rfl
@[simp] theorem valleyTransfer_succ (h : ℕ → ℝ) (x : ℝ) (n : ℕ) :
    valleyTransfer h x (n+1) = h n - valleyTransfer h x n := rfl

/-- A uniform positive margin survives reflection and passage to a larger
half-width. This is the outward propagation from either side of a valley. -/
theorem valleyTransfer_margin (h : ℕ → ℝ) (x m : ℝ) (N : ℕ)
    (hmono : ∀ n < N, h n ≤ h (n+1))
    (hx : m ≤ x ∧ x ≤ h 0-m) :
    ∀ n ≤ N, m ≤ valleyTransfer h x n ∧ valleyTransfer h x n ≤ h n-m := by
  intro n hn
  induction n with
  | zero => exact hx
  | succ n ih =>
    obtain ⟨hl, hu⟩ := ih (by omega)
    have hm := hmono n (by omega)
    simp only [valleyTransfer_succ]
    constructor <;> linarith

/-- The bottom half-width supplies an explicit open interval of valid seeds,
not just one valid seed. -/
theorem valleyTransfer_strict (h : ℕ → ℝ) (x : ℝ) (N : ℕ)
    (hmono : ∀ n < N, h n ≤ h (n+1)) (hx : 0 < x ∧ x < h 0) :
    ∀ n ≤ N, 0 < valleyTransfer h x n ∧ valleyTransfer h x n < h n := by
  intro n hn
  induction n with
  | zero => exact hx
  | succ n ih =>
    obtain ⟨hl, hu⟩ := ih (by omega)
    have hm := hmono n (by omega)
    simp only [valleyTransfer_succ]
    constructor <;> linarith

/-- Perturbing each half-width by at most `δ` incurs at most `n*δ`
error, in addition to the initial error. -/
theorem valleyTransfer_perturbation (h k : ℕ → ℝ) (x y δ : ℝ) (N : ℕ)
    (herror : ∀ n < N, |h n-k n| ≤ δ) :
    ∀ n ≤ N, |valleyTransfer h x n-valleyTransfer k y n| ≤ |x-y|+n*δ := by
  intro n hn
  induction n with
  | zero => simp
  | succ n ih =>
    have hprev := ih (by omega)
    have he := herror n (by omega)
    have ht := abs_sub (h n-k n) (valleyTransfer h x n-valleyTransfer k y n)
    have hid : h n-valleyTransfer h x n-(k n-valleyTransfer k y n) =
        (h n-k n)-(valleyTransfer h x n-valleyTransfer k y n) := by ring
    simp only [valleyTransfer_succ, hid, Nat.cast_add, Nat.cast_one]
    linarith

/-- Every reflected index depends injectively on the initial seed. Hence a
midpoint equation at any one path piece excludes at most one seed. -/
theorem valleyTransfer_injective (h : ℕ → ℝ) (n : ℕ) :
    Function.Injective (fun x => valleyTransfer h x n) := by
  induction n with
  | zero => intro x y hxy; exact hxy
  | succ n ih =>
    intro x y hxy
    apply ih
    simp only [valleyTransfer_succ] at hxy
    linarith

/-- Scaling the exact recurrence scales all transmitted indices. -/
theorem valleyTransfer_scale (h : ℕ → ℝ) (D x : ℝ) (n : ℕ) :
    valleyTransfer (fun i => D*h i) (D*x) n = D*valleyTransfer h x n := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [valleyTransfer_succ, ih]; ring

/-- Quantitative stability: if the total accumulated error is smaller than
both margins, all perturbed entries stay strictly within their own widths.
The perturbed widths need not themselves be monotone. -/
theorem valleyTransfer_robust (h k : ℕ → ℝ) (x y m δ : ℝ) (N : ℕ)
    (hmono : ∀ n < N, h n ≤ h (n+1))
    (hx : m ≤ x ∧ x ≤ h 0-m)
    (herror : ∀ n ≤ N, |h n-k n| ≤ δ)
    (hsmall : |x-y|+(N+1)*δ < m) (hδ : 0 ≤ δ) :
    ∀ n ≤ N, 0 < valleyTransfer k y n ∧ valleyTransfer k y n < k n := by
  intro n hn
  obtain ⟨hl, hu⟩ := valleyTransfer_margin h x m N hmono hx n hn
  have hp := valleyTransfer_perturbation h k x y δ N
    (fun i hi => herror i (by omega)) n hn
  have he := herror n hn
  have hcast : (n:ℝ) ≤ N := by exact_mod_cast hn
  have hmul := mul_le_mul_of_nonneg_right hcast hδ
  obtain ⟨hpl,hpu⟩ := abs_le.mp hp
  obtain ⟨hel,heu⟩ := abs_le.mp he
  constructor <;> nlinarith

/-- Finitely many injective tests exclude at most one candidate each. -/
theorem exists_avoiding_injective_tests {α β ι : Type*}
    (candidates : Finset α) (tests : Finset ι) (f : ι → α → β) (bad : ι → β)
    (hinj : ∀ i ∈ tests, Function.Injective (f i))
    (hcount : tests.card < candidates.card) :
    ∃ x ∈ candidates, ∀ i ∈ tests, f i x ≠ bad i := by
  classical
  let forbidden := tests.biUnion (fun i => candidates.filter (fun x => f i x = bad i))
  have hsingle (i) (hi : i ∈ tests) :
      (candidates.filter (fun x => f i x = bad i)).card ≤ 1 := by
    apply Finset.card_le_one.mpr
    intro a ha b hb
    apply hinj i hi
    exact (Finset.mem_filter.mp ha).2.trans (Finset.mem_filter.mp hb).2.symm
  have hcard : forbidden.card ≤ tests.card := by
    calc
      forbidden.card ≤ ∑ i ∈ tests, (candidates.filter (fun x => f i x = bad i)).card :=
        Finset.card_biUnion_le
      _ ≤ ∑ _i ∈ tests, 1 := Finset.sum_le_sum hsingle
      _ = tests.card := by simp
  obtain ⟨x,hx,hnot⟩ := Finset.exists_mem_notMem_of_card_lt_card (hcard.trans_lt hcount)
  refine ⟨x,hx,?_⟩
  intro i hi he
  exact hnot (Finset.mem_biUnion.mpr ⟨i,hi,Finset.mem_filter.mpr ⟨hx,he⟩⟩)

/-- Explicit integer interval criterion for avoiding all midpoint tests.
No assumption about the locations of the forbidden values is needed. -/
theorem exists_integer_avoiding_tests {β ι : Type*}
    (L U : ℤ) (tests : Finset ι) (f : ι → ℤ → β) (bad : ι → β)
    (hinj : ∀ i ∈ tests, Function.Injective (f i))
    (hwidth : (tests.card : ℤ) < U+1-L) :
    ∃ x : ℤ, L ≤ x ∧ x ≤ U ∧ ∀ i ∈ tests, f i x ≠ bad i := by
  have hc : tests.card < (Finset.Icc L U).card := by
    rw [Int.card_Icc]
    omega
  obtain ⟨x,hx,ht⟩ := exists_avoiding_injective_tests (Finset.Icc L U) tests f bad hinj hc
  exact ⟨x,(Finset.mem_Icc.mp hx).1,(Finset.mem_Icc.mp hx).2,ht⟩

/-- Both directions away from a minimum are simultaneously strictly valid.
The right outgoing seed is the reflection of the left incoming seed. -/
theorem valleyTransfer_two_rays (left right : ℕ → ℝ) (x : ℝ) (L R : ℕ)
    (hbottom : left 0 = right 0)
    (hl : ∀ n < L, left n ≤ left (n+1))
    (hr : ∀ n < R, right n ≤ right (n+1))
    (hx : 0 < x ∧ x < left 0) :
    (∀ n ≤ L, 0 < valleyTransfer left x n ∧ valleyTransfer left x n < left n) ∧
    (∀ n ≤ R, 0 < valleyTransfer right (left 0-x) n ∧
      valleyTransfer right (left 0-x) n < right n) := by
  constructor
  · exact valleyTransfer_strict left x L hl hx
  · apply valleyTransfer_strict right (left 0-x) R hr
    constructor <;> linarith [hx.1, hx.2]

/-- Scaled positive valley rays tolerate bounded rounding errors independently
of the scale. The available initial-error budget grows linearly with `D`. -/
theorem valleyTransfer_scaled_robust (h k : ℕ → ℝ) (x y m δ D : ℝ) (N : ℕ)
    (hD : 0 ≤ D)
    (hmono : ∀ n < N, h n ≤ h (n+1))
    (hx : m ≤ x ∧ x ≤ h 0-m)
    (herror : ∀ n ≤ N, |D*h n-k n| ≤ δ)
    (hsmall : |D*x-y|+(N+1)*δ < D*m) (hδ : 0 ≤ δ) :
    ∀ n ≤ N, 0 < valleyTransfer k y n ∧ valleyTransfer k y n < k n := by
  apply valleyTransfer_robust (fun n => D*h n) k (D*x) y (D*m) δ N
  · intro n hn
    exact mul_le_mul_of_nonneg_left (hmono n hn) hD
  · constructor
    · exact mul_le_mul_of_nonneg_left hx.1 hD
    · have hh := mul_le_mul_of_nonneg_left hx.2 hD
      nlinarith
  · exact herror
  · exact hsmall
  · exact hδ

end ExactPath
