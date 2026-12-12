import ExactPath.DiscrepancyPairs

namespace ExactPath.Discrepancy

/-- Arithmetic mean, used only after nonemptiness has been checked. -/
noncomputable def mean (l : List ℝ) : ℝ := l.sum / l.length

theorem sum_centered {α : Type*} (f : α → ℝ) (l : List α) (μ : ℝ) :
    (l.map (fun a => f a - μ)).sum = (l.map f).sum - l.length * μ := by
  induction l with
  | nil => simp
  | cons a l ih => simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.cast_add,
      Nat.cast_one, ih]; ring

theorem mean_bounds (l : List ℝ) (hl : l ≠ []) {a b : ℝ}
    (ha : ∀ x ∈ l, a ≤ x) (hb : ∀ x ∈ l, x ≤ b) :
    a ≤ mean l ∧ mean l ≤ b := by
  have hn : 0 < (l.length : ℝ) := by exact_mod_cast List.length_pos_iff_ne_nil.mpr hl
  have hlo := List.card_nsmul_le_sum l a ha
  have hhi := List.sum_le_card_nsmul l b hb
  simp only [nsmul_eq_mul] at hlo hhi
  constructor
  · exact (le_div_iff₀ hn).mpr (by nlinarith)
  · exact (div_le_iff₀ hn).mpr (by nlinarith)

theorem centered_sum_zero {α : Type*} (f : α → ℝ) (l : List α) (hl : l ≠ []) :
    (l.map (fun a => f a - mean (l.map f))).sum = 0 := by
  have hn : (l.length : ℝ) ≠ 0 := by
    have hp : 0 < (l.length : ℝ) := by exact_mod_cast List.length_pos_iff_ne_nil.mpr hl
    linarith
  rw [sum_centered]
  simp only [mean, List.length_map]
  rw [mul_comm _ (_ / _), div_mul_cancel₀ _ hn, sub_self]

/-- Diameter at most D forces each deviation from the mean to be at most D,
regardless of the number of entries. -/
theorem deviation_mean_le_of_diameter {α : Type*} (f : α → ℝ) (l : List α)
    (D : ℝ) (hdiam : ∀ a ∈ l, ∀ b ∈ l, |f a-f b| ≤ D) :
    ∀ a ∈ l, |f a - mean (l.map f)| ≤ D := by
  intro a ha
  have hl : l.map f ≠ [] := by
    intro h
    have : f a ∈ l.map f := List.mem_map.mpr ⟨a,ha,rfl⟩
    simp [h] at this
  have hbounds := mean_bounds (l.map f) hl
    (a := f a-D) (b := f a+D)
    (by intro x hx; obtain ⟨b,hb,rfl⟩ := List.mem_map.mp hx
        have hd := abs_le.mp (hdiam a ha b hb); linarith)
    (by intro x hx; obtain ⟨b,hb,rfl⟩ := List.mem_map.mp hx
        have hd := abs_le.mp (hdiam a ha b hb); linarith)
  rw [abs_le]
  constructor <;> linarith [hbounds.1,hbounds.2]

/-- The zero-mean permutation theorem with only a diameter hypothesis. -/
theorem exists_mean_balanced_perm {α : Type*} (f : α → ℝ) (l : List α)
    (D : ℝ) (hD : 0 ≤ D) (hl : l ≠ [])
    (hdiam : ∀ a ∈ l, ∀ b ∈ l, |f a-f b| ≤ D) :
    ∃ q : List α, q.Perm l ∧
      ∀ j, |prefixSum (fun a => f a-mean (l.map f)) q j| ≤ D :=
  exists_balanced_perm _ l D hD (deviation_mean_le_of_diameter f l D hdiam)
    (centered_sum_zero f l hl)

end ExactPath.Discrepancy
